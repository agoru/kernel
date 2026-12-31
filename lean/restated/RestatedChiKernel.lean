module

prelude
public import Any3
public import BackChains
public import ChiKernel
public import Core
public import ENativeSix1
public import Exchanges
public import HostBonds
public import Hosts
public import Parts
public import Q6Rows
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

theorem ChiKernel.chi7_0121 :
    K (tri T F (tri F F (tri T T B))) (tri F F (tri F B (tri T T B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0241 :
    K (tri F B (tri B B (tri F F B))) (tri B B (tri B T (tri F F B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0001 :
    K (tri T B (tri B B (tri F F F))) (tri B B (tri B F (tri F F F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0058 :
    K (tri T B (tri F T (tri T T B))) (tri T B (tri T T (tri T B B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0390 :
    K (tri F B (tri T B (tri B B B))) (tri F B (tri B B (tri B F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0483 :
    K (tri B B (tri T T (tri T B T))) (tri B T (tri T T (tri F B T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0558 :
    K (tri B T (tri T T (tri T B B))) (tri T T (tri T F (tri T B B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0126 :
    K (tri T F (tri F F (tri T B B))) (tri F F (tri F B (tri T B B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0194 :
    K (tri T B (tri B T (tri B B B))) (tri T B (tri B B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0426 :
    K (tri B F (tri T F (tri B B B))) (tri B F (tri T B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0177 :
    K (tri F F (tri T F (tri F F F))) (tri F F (tri F F (tri F B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0311 :
    K (tri F F (tri F F (tri T T T))) (tri F F (tri F T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0080 :
    K (tri B B (tri T B (tri B B B))) (tri B B (tri B B (tri B F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0472 :
    K (tri F T (tri F F (tri F T B))) (tri F F (tri F F (tri B T B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0056 :
    K (tri T T (tri T B (tri B B B))) (tri T T (tri B B (tri B F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0522 :
    K (tri T F (tri F F (tri B B B))) (tri T F (tri F B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0631 :
    K (tri F B (tri B T (tri B B B))) (tri F B (tri B B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0091 :
    K (tri F B (tri B B (tri T T T))) (tri F B (tri B T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0133 :
    K (tri T F (tri F F (tri F F B))) (tri F F (tri F B (tri F F B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0318 :
    K (tri B F (tri T F (tri T T T))) (tri B F (tri T T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0197 :
    K (tri T F (tri T F (tri T T T))) (tri T F (tri T T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi5_0023 :
    K (tri F F (tri B B B)) (tri F B (tri B B T)) :=
  @Tristar3.ThmEN1.t0001 Word tri B T F K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eTFB eBFT eFBT eTBF eFTB eBTF (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0623 :
    K (tri T T (tri F T (tri B B B))) (tri T T (tri F B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0213 :
    K (tri B T (tri F T (tri B B B))) (tri B T (tri F B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0457 :
    K (tri B F (tri F F (tri T T F))) (tri F F (tri F T (tri T T F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0266 :
    K (tri B T (tri B B (tri B F F))) (tri B B (tri B B (tri F F F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0655 :
    K (tri F F (tri F F (tri F F T))) (tri B B (tri B B (tri B B T))) :=
    Root.B6_F6 pushM pullM sym nest tsen trans eBFT eBTF eTFB _

theorem ChiKernel.chi7_0004 :
    K (tri T B (tri B B (tri F T B))) (tri B B (tri B F (tri F T B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.rev3_TFT :
    K (tri T T (tri T B (tri B B (tri F F F)))) (tri T T (tri T F (tri F F (tri T T T)))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _))))))))

theorem ChiKernel.rev3_BTT :
    K (tri B B (tri B F (tri F F (tri F F F)))) (tri T T (tri T T (tri T T (tri B B B)))) :=
    sym _ _ (Root.B6F3_F3T6 pushM pullM sym nest tsen trans eTBF eBTF eBFT eFTB eFBT)

theorem ChiKernel.chi7_0643 :
    K (tri B T (tri B T (tri B B B))) (tri B T (tri B B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0041 :
    K (tri F B (tri T T (tri T T T))) (tri F T (tri T T (tri F T T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0069 :
    K (tri F F (tri T B (tri B B T))) (tri F F (tri B B (tri B F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0252 :
    K (tri T B (tri F F (tri F B B))) (tri T F (tri F F (tri T B B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0336 :
    K (tri F T (tri T T (tri B T B))) (tri T T (tri T B (tri B T B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0660 :
    K (tri B T (tri T T (tri T T T))) (tri B B (tri B B (tri B B B))) :=
  Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eBTF eFTB eBFT T) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _

theorem ChiKernel.chi7_0431 :
    K (tri B B (tri F F (tri B B B))) (tri B B (tri F B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0304 :
    K (tri T F (tri B F (tri T T T))) (tri T F (tri B T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0528 :
    K (tri F F (tri B B (tri T T T))) (tri F F (tri B T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0545 :
    K (tri B T (tri T T (tri B F F))) (tri T T (tri T F (tri B F F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0099 :
    K (tri F T (tri T B (tri T T T))) (tri F T (tri T T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0432 :
    K (tri B B (tri B T (tri F F F))) (tri B B (tri B F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0300 :
    K (tri T T (tri B T (tri B B B))) (tri T T (tri B B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0341 :
    K (tri F T (tri T T (tri B F T))) (tri T T (tri T B (tri B F T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.rev3_TTF :
    K (tri T T (tri T T (tri T T (tri F F F)))) (tri F F (tri F T (tri T T (tri T T T)))) :=
  @Tristar3.Hosts.ret_T_F Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eBFT eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0581 :
    K (tri F T (tri B B (tri B B B))) (tri F B (tri B B (tri F B B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0510 :
    K (tri B T (tri F T (tri T T B))) (tri B T (tri T T (tri T B B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0583 :
    K (tri F T (tri B B (tri B F B))) (tri F B (tri B B (tri F F B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.rev3_BFT :
    K (tri B B (tri B T (tri T T (tri B B B)))) (tri T T (tri T F (tri F F (tri B B B)))) :=
    Root.B3F3_F3T3_2 pushM pullM sym nest tsen trans eBTF _

theorem ChiKernel.chi7_0050 :
    K (tri B F (tri B B (tri B B B))) (tri B B (tri B B (tri T B B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0203 :
    K (tri F F (tri F B (tri F F F))) (tri F F (tri F F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi5_0030 :
    K (tri B B (tri T T T)) (tri B T (tri T T F)) :=
  @Tristar3.ThmEN1.t0001 Word tri T F B K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eFBT eTBF eBTF eFTB eBFT eTFB (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0346 :
    K (tri F T (tri T T (tri T F T))) (tri T T (tri T B (tri T F T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0230 :
    K (tri F B (tri B B (tri T T T))) (tri B B (tri B T (tri T T T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0469 :
    K (tri F T (tri F F (tri F F F))) (tri F F (tri F F (tri B F F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0171 :
    K (tri T F (tri B T (tri T T T))) (tri T F (tri T T (tri T F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0209 :
    K (tri B F (tri B T (tri B B B))) (tri B F (tri B B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0294 :
    K (tri B T (tri T F (tri F F T))) (tri B T (tri F F (tri F B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0043 :
    K (tri F B (tri T T (tri T B T))) (tri F T (tri T T (tri F B T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0188 :
    K (tri B B (tri T F (tri F F T))) (tri B B (tri F F (tri F B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi5_0003 :
    K (tri T B (tri B B T)) (tri B B (tri B F T)) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.rev3_TFF :
    K (tri T T (tri T B (tri B B (tri B B B)))) (tri F F (tri F F (tri F F (tri T T T)))) :=
    sym _ _ (Root.B6F3_F3T6 pushM pullM sym nest tsen trans eFTB eTFB eTBF eBFT eBTF)

theorem ChiKernel.chi7_0219 :
    K (tri F B (tri B B (tri B B F))) (tri B B (tri B T (tri B B F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0492 :
    K (tri T B (tri T B (tri B B F))) (tri T B (tri B B (tri B F F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.cubetw_FB (w : Word) :
    K (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w)))))) (tri T T (tri T T (tri T T (tri T T (tri T F (tri F F w)))))) :=
    sym _ _ (Root.B9F3_F3T9_2 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0120 :
    K (tri T F (tri F F (tri T F T))) (tri F F (tri F B (tri T F T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0515 :
    K (tri T T (tri F T (tri F F F))) (tri T T (tri F F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0108 :
    K (tri B B (tri B F (tri B B B))) (tri B B (tri B B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.rev3_TTT :
    K (tri T T (tri T T (tri T T (tri T T T)))) (tri T T (tri T T (tri T T (tri T T T)))) :=
    Core.refl pushM pullM sym nest tsen trans _

theorem ChiKernel.chi7_0279 :
    K (tri T F (tri T F (tri F F T))) (tri T F (tri F F (tri F B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0447 :
    K (tri B F (tri F F (tri B B T))) (tri F F (tri F T (tri B B T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.rev3_FTF :
    K (tri F F (tri F B (tri B B (tri T T T)))) (tri F F (tri F T (tri T T (tri F F F)))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _))))))))

theorem ChiKernel.chi5_0019 :
    K (tri F T (tri T T F)) (tri T T (tri T B F)) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0659 :
    K (tri F F (tri F F (tri F F F))) (tri F T (tri T T (tri T T T))) :=
  Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _

theorem ChiKernel.chi7_0645 :
    K (tri B T (tri F F (tri T T T))) (tri B T (tri F T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0560 :
    K (tri B T (tri T T (tri F T F))) (tri T T (tri T F (tri F T F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0272 :
    K (tri T T (tri F B (tri B B T))) (tri T T (tri B B (tri B T T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0308 :
    K (tri F B (tri T T (tri B B B))) (tri F B (tri T B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0008 :
    K (tri T B (tri B B (tri F B F))) (tri B B (tri B F (tri F B F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0025 :
    K (tri T B (tri B B (tri T T F))) (tri B B (tri B F (tri T T F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0268 :
    K (tri B T (tri B B (tri B T F))) (tri B B (tri B B (tri F T F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0314 :
    K (tri F T (tri B B (tri F F F))) (tri F T (tri B F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0256 :
    K (tri F F (tri T T (tri T B F))) (tri F T (tri T T (tri B B F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0124 :
    K (tri T F (tri F F (tri T B T))) (tri F F (tri F B (tri T B T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0371 :
    K (tri B T (tri F F (tri F T F))) (tri B F (tri F F (tri B T F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0032 :
    K (tri T T (tri F F (tri F F F))) (tri T F (tri F F (tri B F F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0181 :
    K (tri B F (tri F B (tri B B T))) (tri B F (tri B B (tri B T T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0180 :
    K (tri F T (tri F B (tri B B B))) (tri F T (tri B B (tri B T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0187 :
    K (tri B B (tri T F (tri F F B))) (tri B B (tri F F (tri F B B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0326 :
    K (tri F T (tri T T (tri F F B))) (tri T T (tri T B (tri F F B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0520 :
    K (tri T F (tri B T (tri F F F))) (tri T F (tri B F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi5_0014 :
    K (tri F B (tri B B T)) (tri B B (tri B T T)) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0419 :
    K (tri F F (tri F F (tri B B B))) (tri F F (tri F B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0394 :
    K (tri F T (tri B F (tri F F B))) (tri F T (tri F F (tri F T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.cubelap_B (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _) (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _)))))))) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (tsen _ _ _ _ _))))))))))))))))

theorem ChiKernel.chi7_0202 :
    K (tri F F (tri T T (tri B B B))) (tri F F (tri T B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0006 :
    K (tri T B (tri B B (tri F T F))) (tri B B (tri B F (tri F T F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.cubetw_BF (w : Word) :
    K (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F w)))))) (tri T T (tri T T (tri T T (tri T T (tri T B (tri B B w)))))) :=
    sym _ _ (Root.B9F3_F3T9_2 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi5_0032 :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K B T F pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eTBF eTFB eFTB

theorem ChiKernel.chi7_0247 :
    K (tri T B (tri F F (tri F T B))) (tri T F (tri F F (tri T T B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi5_0021 :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K F T B pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eTFB eTBF eBTF

theorem ChiKernel.chi7_0248 :
    K (tri T B (tri F F (tri F T T))) (tri T F (tri F F (tri T T T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0570 :
    K (tri T F (tri T T (tri T F T))) (tri T T (tri T T (tri B F T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0147 :
    K (tri F B (tri F F (tri F T B))) (tri F F (tri F F (tri T T B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0258 :
    K (tri F F (tri T T (tri T B T))) (tri F T (tri T T (tri B B T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0361 :
    K (tri F F (tri B B (tri B F F))) (tri F B (tri B B (tri T F F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0024 :
    K (tri T B (tri B B (tri T F B))) (tri B B (tri B F (tri T F B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0364 :
    K (tri F F (tri B B (tri B T B))) (tri F B (tri B B (tri T T B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0046 :
    K (tri B F (tri B B (tri B T T))) (tri B B (tri B B (tri T T T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0398 :
    K (tri B F (tri B F (tri F F T))) (tri B F (tri F F (tri F T T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi5_0012 :
    K (tri B F (tri T T T)) (tri B T (tri T T B)) :=
  @Tristar3.ThmEN1.t0004 Word tri F T B K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eTBF eFBT eBFT eTFB eBTF eFTB (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0044 :
    K (tri F B (tri T T (tri T B F))) (tri F T (tri T T (tri F B F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0201 :
    K (tri F B (tri F T (tri B B B))) (tri F B (tri F B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0104 :
    K (tri B T (tri T F (tri B B B))) (tri B T (tri T B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0162 :
    K (tri B F (tri T T (tri T T T))) (tri B T (tri T T (tri B T T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0135 :
    K (tri T F (tri F F (tri F F F))) (tri F F (tri F B (tri F F F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0002 :
    K (tri T B (tri B B (tri F F B))) (tri B B (tri B F (tri F F B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0608 :
    K (tri F F (tri B T (tri T T T))) (tri F F (tri T T (tri T F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0370 :
    K (tri B T (tri F F (tri F T T))) (tri B F (tri F F (tri B T T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0401 :
    K (tri B T (tri T B (tri B B F))) (tri B T (tri B B (tri B F F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0557 :
    K (tri B T (tri T T (tri T B F))) (tri T T (tri T F (tri T B F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0254 :
    K (tri F F (tri T T (tri T T F))) (tri F T (tri T T (tri B T F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0591 :
    K (tri B B (tri F F (tri F F B))) (tri B F (tri F F (tri T F B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0553 :
    K (tri B T (tri T T (tri T T B))) (tri T T (tri T F (tri T T B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0144 :
    K (tri T T (tri B B (tri B B B))) (tri T B (tri B B (tri F B B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0281 :
    K (tri F B (tri T F (tri F F B))) (tri F B (tri F F (tri F B B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0102 :
    K (tri B F (tri T B (tri T T T))) (tri B F (tri T T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0273 :
    K (tri T T (tri F B (tri B B F))) (tri T T (tri B B (tri B T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0159 :
    K (tri B F (tri T T (tri T F B))) (tri B T (tri T T (tri B F B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0205 :
    K (tri F T (tri F F (tri T T T))) (tri F T (tri F T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0451 :
    K (tri B F (tri F F (tri T B B))) (tri F F (tri F T (tri T B B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0399 :
    K (tri B F (tri B F (tri F F F))) (tri B F (tri F F (tri F T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0393 :
    K (tri F F (tri F T (tri T T T))) (tri F F (tri T T (tri T B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0533 :
    K (tri B F (tri B F (tri B B B))) (tri B F (tri B B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0519 :
    K (tri T B (tri T T (tri F F F))) (tri T B (tri T F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0092 :
    K (tri F B (tri T F (tri B B B))) (tri F B (tri T B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi5_0024 :
    K (tri B T (tri F F F)) (tri B F (tri F F B)) :=
  @Tristar3.ThmEN1.t0004 Word tri T F B K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eFBT eTBF eBTF eFTB eBFT eTFB (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0117 :
    K (tri T F (tri F F (tri B T T))) (tri F F (tri F B (tri B T T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0658 :
    K (tri T B (tri B B (tri B B B))) (tri T F (tri F F (tri F F F))) :=
  Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _

theorem ChiKernel.chi7_0237 :
    K (tri F B (tri B B (tri F T B))) (tri B B (tri B T (tri F T B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi5_0005 :
    K (tri F B (tri T T T)) (tri F T (tri T T F)) :=
  @Tristar3.ThmEN1.t0004 Word tri B T F K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eTFB eBFT eFBT eTBF eFTB eBTF (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0517 :
    K (tri T B (tri F B (tri T T T))) (tri T B (tri F T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0632 :
    K (tri F B (tri T B (tri F F F))) (tri F B (tri T F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi5_0025 :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K B F T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFBT eFTB eTFB

theorem ChiKernel.chi7_0292 :
    K (tri B T (tri T F (tri F F F))) (tri B T (tri F F (tri F B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0552 :
    K (tri B T (tri T T (tri T F T))) (tri T T (tri T F (tri T F T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0013 :
    K (tri T B (tri B B (tri B B F))) (tri B B (tri B F (tri B B F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0090 :
    K (tri T F (tri F T (tri F F F))) (tri T F (tri F F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0575 :
    K (tri T F (tri T T (tri T B F))) (tri T T (tri T T (tri B B F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0114 :
    K (tri T F (tri F F (tri B F B))) (tri F F (tri F B (tri B F B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0014 :
    K (tri T B (tri B B (tri B B B))) (tri B B (tri B F (tri B B B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0516 :
    K (tri T T (tri B B (tri T T T))) (tri T T (tri B T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0450 :
    K (tri B F (tri F F (tri B F F))) (tri F F (tri F T (tri B F F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0137 :
    K (tri T T (tri B B (tri B F B))) (tri T B (tri B B (tri F F B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0605 :
    K (tri F B (tri F B (tri B B B))) (tri F B (tri B B (tri B T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi5_0011 :
    K (tri F B (tri F F F)) (tri F F (tri F F T)) :=
  @Tristar3.ThmEN1.t0003 Word tri B T F K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eTFB eBFT eFBT eTBF eFTB eBTF (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi5_0028 :
    K (tri T F (tri B B B)) (tri T B (tri B B T)) :=
  @Tristar3.ThmEN1.t0004 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0096 :
    K (tri F F (tri B F (tri B B B))) (tri F F (tri B B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.rev3_BTB :
    K (tri B B (tri B F (tri F F (tri T T T)))) (tri B B (tri B T (tri T T (tri B B B)))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _))))))))

theorem ChiKernel.chi7_0040 :
    K (tri F B (tri T T (tri T T B))) (tri F T (tri T T (tri F T B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0601 :
    K (tri T F (tri F B (tri B B F))) (tri T F (tri B B (tri B T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi5_0008 :
    K (tri T F (tri F F T)) (tri F F (tri F B T)) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0270 :
    K (tri B T (tri B B (tri B T T))) (tri B B (tri B B (tri F T T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi5_0016 :
    K (tri T B (tri F F F)) (tri T F (tri F F T)) :=
  @Tristar3.ThmEN1.t0004 Word tri B F T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eFTB eBTF eTBF eFBT eTFB eBFT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi5_0036 :
    K (tri B B (tri F F F)) (tri B F (tri F F T)) :=
  @Tristar3.ThmEN1.t0001 Word tri F T B K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eTBF eFBT eBFT eTFB eBTF eFTB (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0061 :
    K (tri T F (tri B F (tri F F T))) (tri T F (tri F F (tri F T T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0153 :
    K (tri F B (tri F F (tri F F F))) (tri F F (tri F F (tri T F F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0155 :
    K (tri B F (tri T T (tri T B T))) (tri B T (tri T T (tri B B T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0403 :
    K (tri B B (tri F T (tri T T F))) (tri B B (tri T T (tri T B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0261 :
    K (tri F F (tri T T (tri T F F))) (tri F T (tri T T (tri B F F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0316 :
    K (tri B F (tri F T (tri B B B))) (tri B F (tri F B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.rev2_FB (w : Word) :
    K (tri F F (tri F T (tri T T w))) (tri B B (tri B F (tri F F w))) :=
  @Tristar3.hub6_yyyzzz Word tri B F T K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b T d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBFT) w

theorem ChiKernel.chi7_0005 :
    K (tri T B (tri B B (tri F T T))) (tri B B (tri B F (tri F T T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0138 :
    K (tri T T (tri B B (tri B F T))) (tri T B (tri B B (tri F F T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0384 :
    K (tri T B (tri B F (tri F F F))) (tri T B (tri F F (tri F T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0586 :
    K (tri B B (tri F F (tri F B B))) (tri B F (tri F F (tri T B B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0383 :
    K (tri T B (tri B F (tri F F T))) (tri T B (tri F F (tri F T T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0650 :
    K (tri T T (tri T T (tri T T F))) (tri F F (tri F F (tri F F F))) :=
  @Tristar3.BackChains.kS7 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0036 :
    K (tri T T (tri F F (tri F T T))) (tri T F (tri F F (tri B T T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0217 :
    K (tri F B (tri B B (tri B B B))) (tri B B (tri B T (tri B B B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0386 :
    K (tri T F (tri T B (tri B B F))) (tri T F (tri B B (tri B F F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0289 :
    K (tri B F (tri B T (tri T T T))) (tri B F (tri T T (tri T F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0607 :
    K (tri F F (tri B T (tri T T B))) (tri F F (tri T T (tri T F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0260 :
    K (tri F F (tri T T (tri T F T))) (tri F T (tri T T (tri B F T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0263 :
    K (tri B T (tri B B (tri B B T))) (tri B B (tri B B (tri F B T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0652 :
    K (tri T T (tri T T (tri T T T))) (tri T B (tri B B (tri B B B))) :=
  Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eBTF eFTB eBFT T) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _

theorem ChiKernel.chi7_0365 :
    K (tri F F (tri B B (tri B T T))) (tri F B (tri B B (tri T T T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0149 :
    K (tri F B (tri F F (tri F B B))) (tri F F (tri F F (tri T B B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0103 :
    K (tri B T (tri B B (tri T T T))) (tri B T (tri B T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0465 :
    K (tri T F (tri B B (tri B F B))) (tri T B (tri B B (tri T F B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0580 :
    K (tri F T (tri B B (tri B B F))) (tri F B (tri B B (tri F B F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0094 :
    K (tri F F (tri T T (tri F F F))) (tri F F (tri T F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.rev2_FT (w : Word) :
    K (tri F F (tri F B (tri B B w))) (tri T T (tri T F (tri F F w))) :=
  @Tristar3.hub6_yyyzzz Word tri T F B K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b B d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTFB) w

theorem ChiKernel.chi7_0128 :
    K (tri T F (tri F F (tri F T F))) (tri F F (tri F B (tri F T F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0421 :
    K (tri F T (tri F T (tri F F F))) (tri F T (tri F F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0574 :
    K (tri T F (tri T T (tri T B T))) (tri T T (tri T T (tri B B T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0125 :
    K (tri T F (tri F F (tri T B F))) (tri F F (tri F B (tri T B F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0540 :
    K (tri B B (tri B B (tri T T T))) (tri B B (tri B T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi5_0002 :
    K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K T B F pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBTF eBFT eFBT

theorem ChiKernel.chi7_0592 :
    K (tri B B (tri F F (tri F T F))) (tri B F (tri F F (tri T T F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0170 :
    K (tri T F (tri B T (tri T T B))) (tri T F (tri T T (tri T F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0184 :
    K (tri B T (tri B T (tri T T F))) (tri B T (tri T T (tri T F F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0232 :
    K (tri F B (tri B B (tri T B T))) (tri B B (tri B T (tri T B T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0152 :
    K (tri F B (tri F F (tri F F T))) (tri F F (tri F F (tri T F T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0221 :
    K (tri F B (tri B B (tri B F F))) (tri B B (tri B T (tri B F F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0233 :
    K (tri F B (tri B B (tri T B F))) (tri B B (tri B T (tri T B F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0357 :
    K (tri T B (tri T T (tri T F B))) (tri T T (tri T T (tri F F B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0161 :
    K (tri B F (tri T T (tri T T B))) (tri B T (tri T T (tri B T B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0228 :
    K (tri F B (tri B B (tri T F T))) (tri B B (tri B T (tri T F T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0042 :
    K (tri F B (tri T T (tri T T F))) (tri F T (tri T T (tri F T F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0594 :
    K (tri B B (tri F F (tri F T T))) (tri B F (tri F F (tri T T T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0463 :
    K (tri T F (tri B B (tri B F T))) (tri T B (tri B B (tri T F T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0568 :
    K (tri T F (tri T T (tri T F F))) (tri T T (tri T T (tri B F F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0385 :
    K (tri T F (tri T B (tri B B T))) (tri T F (tri B B (tri B F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0320 :
    K (tri B T (tri T T (tri B B B))) (tri B T (tri T B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0565 :
    K (tri B T (tri T T (tri F F B))) (tri T T (tri T F (tri F F B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0100 :
    K (tri B F (tri F F (tri B B B))) (tri B F (tri F B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0442 :
    K (tri B F (tri F F (tri B T T))) (tri F F (tri F T (tri B T T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0255 :
    K (tri F F (tri T T (tri T T B))) (tri F T (tri T T (tri B T B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0523 :
    K (tri F B (tri B T (tri F F F))) (tri F B (tri B F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0395 :
    K (tri F T (tri B F (tri F F T))) (tri F T (tri F F (tri F T T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0491 :
    K (tri T B (tri T B (tri B B T))) (tri T B (tri B B (tri B F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0498 :
    K (tri F B (tri F T (tri T T B))) (tri F B (tri T T (tri T B B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0641 :
    K (tri B F (tri B F (tri T T T))) (tri B F (tri B T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.rev2_TF (w : Word) :
    K (tri T T (tri T B (tri B B w))) (tri F F (tri F T (tri T T w))) :=
  @Tristar3.hub6_yyyzzz Word tri F T B K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b B d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFTB) w

theorem ChiKernel.chi7_0476 :
    K (tri F T (tri F F (tri F B F))) (tri F F (tri F F (tri B B F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0411 :
    K (tri T B (tri T F (tri B B B))) (tri T B (tri T B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0630 :
    K (tri T F (tri F F (tri T T T))) (tri T F (tri F T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0448 :
    K (tri B F (tri F F (tri B F B))) (tri F F (tri F T (tri B F B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0381 :
    K (tri T T (tri F T (tri T T T))) (tri T T (tri T T (tri T B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0622 :
    K (tri T T (tri T F (tri T T T))) (tri T T (tri T T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.rev3_FTT :
    K (tri F F (tri F B (tri B B (tri B B B)))) (tri T T (tri T T (tri T T (tri F F F)))) :=
    sym _ _ (Root.B6F3_F3T6 pushM pullM sym nest tsen trans eTFB eFTB eFBT eBTF eBFT)

theorem ChiKernel.chi5_0026 :
    K (tri B F (tri F F B)) (tri F F (tri F T B)) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0356 :
    K (tri T B (tri T T (tri T F F))) (tri T T (tri T T (tri F F F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0621 :
    K (tri B B (tri B T (tri T T F))) (tri B B (tri T T (tri T F F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0576 :
    K (tri T F (tri T T (tri T B B))) (tri T T (tri T T (tri B B B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0323 :
    K (tri B B (tri F F (tri T T T))) (tri B B (tri F T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0600 :
    K (tri T B (tri T F (tri F F B))) (tri T B (tri F F (tri F B B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0095 :
    K (tri F F (tri F B (tri T T T))) (tri F F (tri F T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0277 :
    K (tri T F (tri T F (tri F F F))) (tri T F (tri F F (tri F B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0322 :
    K (tri B B (tri T B (tri F F F))) (tri B B (tri T F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.rev3_FTB :
    K (tri F F (tri F B (tri B B (tri F F F)))) (tri B B (tri B T (tri T T (tri F F F)))) :=
    Root.B3F3_F3T3_2 pushM pullM sym nest tsen trans eFBT _

theorem ChiKernel.chi7_0007 :
    K (tri T B (tri B B (tri F B T))) (tri B B (tri B F (tri F B T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0351 :
    K (tri F T (tri T T (tri T T T))) (tri T T (tri T B (tri T T T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0415 :
    K (tri F B (tri B F (tri B B B))) (tri F B (tri B B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0284 :
    K (tri F F (tri F B (tri B B T))) (tri F F (tri B B (tri B T T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0359 :
    K (tri T B (tri T T (tri T T B))) (tri T T (tri T T (tri F T B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0479 :
    K (tri B B (tri T T (tri T T F))) (tri B T (tri T T (tri F T F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0611 :
    K (tri F T (tri T F (tri F F F))) (tri F T (tri F F (tri F B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0593 :
    K (tri B B (tri F F (tri F T B))) (tri B F (tri F F (tri T T B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0353 :
    K (tri T B (tri T T (tri T B T))) (tri T T (tri T T (tri F B T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0215 :
    K (tri B B (tri F B (tri F F F))) (tri B B (tri F F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi5_0009 :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K T F B pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFTB eFBT eBFT

theorem ChiKernel.chi7_0360 :
    K (tri T B (tri T T (tri T T T))) (tri T T (tri T T (tri F T T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0406 :
    K (tri T T (tri T B (tri T T T))) (tri T T (tri T T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0075 :
    K (tri B F (tri F T (tri T T F))) (tri B F (tri T T (tri T B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0193 :
    K (tri T B (tri F F (tri T T T))) (tri T B (tri F T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0410 :
    K (tri T B (tri B B (tri T T T))) (tri T B (tri B T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0198 :
    K (tri T F (tri F T (tri B B B))) (tri T F (tri F B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0481 :
    K (tri B B (tri T T (tri T B F))) (tri B T (tri T T (tri F B F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0246 :
    K (tri T B (tri F F (tri F F T))) (tri T F (tri F F (tri T F T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0374 :
    K (tri B T (tri F F (tri F B B))) (tri B F (tri F F (tri B B B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0214 :
    K (tri B B (tri T T (tri B B B))) (tri B B (tri T B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0473 :
    K (tri F T (tri F F (tri F T T))) (tri F F (tri F F (tri B T T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0034 :
    K (tri T T (tri F F (tri F T F))) (tri T F (tri F F (tri B T F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0343 :
    K (tri F T (tri T T (tri T B B))) (tri T T (tri T B (tri T B B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0123 :
    K (tri T F (tri F F (tri T T F))) (tri F F (tri F B (tri T T F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0648 :
    K (tri B B (tri B B (tri F F F))) (tri B B (tri B F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0328 :
    K (tri F T (tri T T (tri F T B))) (tri T T (tri T B (tri F T B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0474 :
    K (tri F T (tri F F (tri F T F))) (tri F F (tri F F (tri B T F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0590 :
    K (tri B B (tri F F (tri F F F))) (tri B F (tri F F (tri T F F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi5_0022 :
    K (tri T B (tri T T T)) (tri T T (tri T T F)) :=
  @Tristar3.ThmEN1.t0003 Word tri B F T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eFTB eBTF eTBF eFBT eTFB eBFT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0073 :
    K (tri B F (tri F T (tri T T B))) (tri B F (tri T T (tri T B B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0651 :
    K (tri T T (tri T T (tri T T B))) (tri F F (tri F F (tri F F B))) :=
    Root.B6_F6 pushM pullM sym nest tsen trans eFTB eFBT eBTF _

theorem ChiKernel.chi7_0010 :
    K (tri T B (tri B B (tri B T T))) (tri B B (tri B F (tri B T T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0030 :
    K (tri T T (tri F F (tri F B F))) (tri T F (tri F F (tri B B F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.rev3_FBB :
    K (tri F F (tri F T (tri T T (tri T T T)))) (tri B B (tri B B (tri B B (tri F F F)))) :=
    sym _ _ (Root.B6F3_F3T6 pushM pullM sym nest tsen trans eBFT eFBT eFTB eTBF eTFB)

theorem ChiKernel.chi7_0015 :
    K (tri T B (tri B B (tri B B T))) (tri B B (tri B F (tri B B T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0084 :
    K (tri T T (tri B F (tri B B B))) (tri T T (tri B B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0526 :
    K (tri F F (tri T F (tri B B B))) (tri F F (tri T B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0016 :
    K (tri T B (tri B B (tri B F B))) (tri B B (tri B F (tri B F B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0236 :
    K (tri F B (tri B B (tri F T F))) (tri B B (tri B T (tri F T F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0280 :
    K (tri F B (tri T F (tri F F F))) (tri F B (tri F F (tri F B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0501 :
    K (tri F F (tri B F (tri F F T))) (tri F F (tri F F (tri F T T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0303 :
    K (tri T B (tri T F (tri T T T))) (tri T B (tri T T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0052 :
    K (tri B F (tri B B (tri B F B))) (tri B B (tri B B (tri T F B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0218 :
    K (tri F B (tri B B (tri B B T))) (tri B B (tri B T (tri B B T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0508 :
    K (tri B T (tri F T (tri T T T))) (tri B T (tri T T (tri T B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0572 :
    K (tri T F (tri T T (tri T T T))) (tri T T (tri T T (tri B T T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0633 :
    K (tri F B (tri F F (tri T T T))) (tri F B (tri F T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0440 :
    K (tri B F (tri F F (tri F B F))) (tri F F (tri F T (tri F B F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0076 :
    K (tri B T (tri B F (tri F F T))) (tri B T (tri F F (tri F T T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0028 :
    K (tri T T (tri F F (tri F B B))) (tri T F (tri F F (tri B B B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0049 :
    K (tri B F (tri B B (tri B B F))) (tri B B (tri B B (tri T B F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0427 :
    K (tri B T (tri B F (tri B B B))) (tri B T (tri B B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0317 :
    K (tri B F (tri B B (tri F F F))) (tri B F (tri B F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0487 :
    K (tri T T (tri B F (tri F F F))) (tri T T (tri F F (tri F T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0066 :
    K (tri F B (tri B F (tri F F B))) (tri F B (tri F F (tri F T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0129 :
    K (tri T F (tri F F (tri F T B))) (tri F F (tri F B (tri F T B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0097 :
    K (tri F T (tri F F (tri B B B))) (tri F T (tri F B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0207 :
    K (tri F T (tri T B (tri F F F))) (tri F T (tri T F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0387 :
    K (tri T F (tri T B (tri B B B))) (tri T F (tri B B (tri B F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0373 :
    K (tri B T (tri F F (tri F B F))) (tri B F (tri F F (tri B B F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0585 :
    K (tri F T (tri B B (tri B F F))) (tri F B (tri B B (tri F F F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0271 :
    K (tri T T (tri F B (tri B B B))) (tri T T (tri B B (tri B T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi5_0017 :
    K (tri F F (tri T T T)) (tri F T (tri T T B)) :=
  @Tristar3.ThmEN1.t0001 Word tri T B F K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBFT eTFB eFTB eBTF eFBT eTBF (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0543 :
    K (tri B T (tri T T (tri B B F))) (tri T T (tri T F (tri B B F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0430 :
    K (tri B B (tri T B (tri T T T))) (tri B B (tri T T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0638 :
    K (tri F T (tri B F (tri T T T))) (tri F T (tri B T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0098 :
    K (tri F T (tri B T (tri F F F))) (tri F T (tri B F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0105 :
    K (tri B T (tri F T (tri F F F))) (tri B T (tri F F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0083 :
    K (tri T T (tri F B (tri T T T))) (tri T T (tri F T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0275 :
    K (tri T B (tri B T (tri T T F))) (tri T B (tri T T (tri T F F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0324 :
    K (tri B B (tri B T (tri B B B))) (tri B B (tri B B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0216 :
    K (tri B B (tri B F (tri T T T))) (tri B B (tri B T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.rev2_BB (w : Word) :
    K (tri B B (tri B B (tri B B w))) (tri B B (tri B B (tri B B w))) :=
    Core.refl pushM pullM sym nest tsen trans _

theorem ChiKernel.chi7_0009 :
    K (tri T B (tri B B (tri F B B))) (tri B B (tri B F (tri F B B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0542 :
    K (tri B T (tri T T (tri B B T))) (tri T T (tri T F (tri B B T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0055 :
    K (tri T T (tri T B (tri B B F))) (tri T T (tri B B (tri B F F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0513 :
    K (tri B B (tri B F (tri F F T))) (tri B B (tri F F (tri F T T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0654 :
    K (tri B F (tri F F (tri F F F))) (tri B T (tri T T (tri T T T))) :=
  Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _

theorem ChiKernel.chi7_0189 :
    K (tri B B (tri T F (tri F F F))) (tri B B (tri F F (tri F B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0644 :
    K (tri B T (tri T B (tri F F F))) (tri B T (tri T F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0231 :
    K (tri F B (tri B B (tri T T F))) (tri B B (tri B T (tri T T F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0355 :
    K (tri T B (tri T T (tri T F T))) (tri T T (tri T T (tri F F T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0182 :
    K (tri B F (tri F B (tri B B F))) (tri B F (tri B B (tri B T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0428 :
    K (tri B T (tri T T (tri F F F))) (tri B T (tri T F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0482 :
    K (tri B B (tri T T (tri T B B))) (tri B T (tri T T (tri F B B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0494 :
    K (tri T F (tri F T (tri T T F))) (tri T F (tri T T (tri T B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0229 :
    K (tri F B (tri B B (tri T T B))) (tri B B (tri B T (tri T T B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.rev3_TBT :
    K (tri T T (tri T F (tri F F (tri B B B)))) (tri T T (tri T B (tri B B (tri T T T)))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _))))))))

theorem ChiKernel.chi7_0408 :
    K (tri T T (tri B T (tri F F F))) (tri T T (tri B F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0609 :
    K (tri F F (tri B T (tri T T F))) (tri F F (tri T T (tri T F F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0235 :
    K (tri F B (tri B B (tri F T T))) (tri B B (tri B T (tri F T T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0130 :
    K (tri T F (tri F F (tri F B F))) (tri F F (tri F B (tri F B F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0366 :
    K (tri F F (tri B B (tri B T F))) (tri F B (tri B B (tri T T F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.cubetw_BT (w : Word) :
    K (tri B B (tri B T (tri T T (tri T T (tri T T (tri T T w)))))) (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B w)))))) :=
    sym _ _ (Root.B9F3_F3T9_2 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0493 :
    K (tri T F (tri F T (tri T T T))) (tri T F (tri T T (tri T B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0434 :
    K (tri B F (tri F F (tri F F B))) (tri F F (tri F T (tri F F B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.rev3_TBB :
    K (tri T T (tri T F (tri F F (tri F F F)))) (tri B B (tri B B (tri B B (tri T T T)))) :=
    sym _ _ (Root.B6F3_F3T6 pushM pullM sym nest tsen trans eBTF eTBF eTFB eFBT eFTB)

theorem ChiKernel.chi7_0506 :
    K (tri B F (tri T B (tri B B T))) (tri B F (tri B B (tri B F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0145 :
    K (tri F B (tri F F (tri F T T))) (tri F F (tri F F (tri T T T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0274 :
    K (tri T B (tri B T (tri T T T))) (tri T B (tri T T (tri T F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0077 :
    K (tri B T (tri B F (tri F F F))) (tri B T (tri F F (tri F T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.rev3_FFT :
    K (tri F F (tri F F (tri F F (tri T T T)))) (tri T T (tri T F (tri F F (tri F F F)))) :=
  @Tristar3.Hosts.ret_F_T Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eBFT eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0226 :
    K (tri F B (tri B B (tri T F F))) (tri B B (tri B T (tri T F F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0160 :
    K (tri B F (tri T T (tri T T F))) (tri B T (tri T T (tri B T F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0445 :
    K (tri B F (tri F F (tri B B F))) (tri F F (tri F T (tri B B F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0211 :
    K (tri B T (tri B B (tri F F F))) (tri B T (tri B F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0227 :
    K (tri F B (tri B B (tri T F B))) (tri B B (tri B T (tri T F B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0163 :
    K (tri T T (tri T F (tri F F B))) (tri T T (tri F F (tri F B B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0620 :
    K (tri B B (tri B T (tri T T T))) (tri B B (tri T T (tri T F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0168 :
    K (tri T B (tri F B (tri B B B))) (tri T B (tri B B (tri B T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0118 :
    K (tri T F (tri F F (tri T F F))) (tri F F (tri F B (tri T F F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0405 :
    K (tri B B (tri F T (tri T T T))) (tri B B (tri T T (tri T B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0344 :
    K (tri F T (tri T T (tri T B T))) (tri T T (tri T B (tri T B T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0158 :
    K (tri B F (tri T T (tri T F F))) (tri B T (tri T T (tri B F F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.cubetw_TF (w : Word) :
    K (tri T T (tri T F (tri F F (tri F F (tri F F (tri F F w)))))) (tri B B (tri B B (tri B B (tri B B (tri B T (tri T T w)))))) :=
    sym _ _ (Root.B9F3_F3T9_2 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0626 :
    K (tri T B (tri B F (tri T T T))) (tri T B (tri B T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0136 :
    K (tri T T (tri B B (tri B F F))) (tri T B (tri B B (tri F F F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0305 :
    K (tri T F (tri T T (tri B B B))) (tri T F (tri T B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0329 :
    K (tri F T (tri T T (tri F T T))) (tri T T (tri T B (tri F T T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0027 :
    K (tri T B (tri B B (tri T T T))) (tri B B (tri B F (tri T T T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0435 :
    K (tri B F (tri F F (tri F F T))) (tri F F (tri F T (tri F F T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0562 :
    K (tri B T (tri T T (tri F B F))) (tri T T (tri T F (tri F B F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0531 :
    K (tri F T (tri T T (tri F F F))) (tri F T (tri T F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0204 :
    K (tri F F (tri B F (tri T T T))) (tri F F (tri B T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0391 :
    K (tri F F (tri F T (tri T T F))) (tri F F (tri T T (tri T B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.rev2_TT (w : Word) :
    K (tri T T (tri T T (tri T T w))) (tri T T (tri T T (tri T T w))) :=
    Core.refl pushM pullM sym nest tsen trans _

theorem ChiKernel.chi7_0367 :
    K (tri F F (tri B B (tri B B T))) (tri F B (tri B B (tri T B T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0599 :
    K (tri T B (tri T F (tri F F F))) (tri T B (tri F F (tri F B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.n23 (a : Word) (b : Word) (c : Word) (d : Word) (e : Word) :
    K (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  @Tristar3.ChiKernel.n23 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest a b c d e

theorem ChiKernel.chi7_0332 :
    K (tri F T (tri T T (tri F B F))) (tri T T (tri T B (tri F B F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0011 :
    K (tri T B (tri B B (tri B T F))) (tri B B (tri B F (tri B T F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0538 :
    K (tri B B (tri T F (tri B B B))) (tri B B (tri T B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0127 :
    K (tri T F (tri F F (tri F T T))) (tri F F (tri F B (tri F T T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0325 :
    K (tri F T (tri T T (tri F F F))) (tri T T (tri T B (tri F F F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0285 :
    K (tri F F (tri F B (tri B B F))) (tri F F (tri B B (tri B T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0134 :
    K (tri T F (tri F F (tri F F T))) (tri F F (tri F B (tri F F T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0334 :
    K (tri F T (tri T T (tri B T T))) (tri T T (tri T B (tri B T T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0555 :
    K (tri B T (tri T T (tri T T F))) (tri T T (tri T F (tri T T F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0541 :
    K (tri B T (tri T T (tri B B B))) (tri T T (tri T F (tri B B B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0297 :
    K (tri B B (tri F B (tri B B F))) (tri B B (tri B B (tri B T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0416 :
    K (tri F B (tri T T (tri F F F))) (tri F B (tri T F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0625 :
    K (tri T B (tri F B (tri F F F))) (tri T B (tri F F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0490 :
    K (tri T B (tri T B (tri B B B))) (tri T B (tri B B (tri B F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0524 :
    K (tri F B (tri T B (tri T T T))) (tri F B (tri T T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0461 :
    K (tri T F (tri B B (tri B B T))) (tri T B (tri B B (tri T B T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0511 :
    K (tri B B (tri B F (tri F F F))) (tri B B (tri F F (tri F T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0172 :
    K (tri F B (tri B T (tri T T F))) (tri F B (tri T T (tri T F F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0584 :
    K (tri F T (tri B B (tri B F T))) (tri F B (tri B B (tri F F T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.rev3_BBT :
    K (tri B B (tri B B (tri B B (tri T T T)))) (tri T T (tri T B (tri B B (tri B B B)))) :=
  @Tristar3.Hosts.ret_B_T Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eFTB eBFT eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0588 :
    K (tri B B (tri F F (tri F B F))) (tri B F (tri F F (tri T B F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0615 :
    K (tri B F (tri T F (tri F F B))) (tri B F (tri F F (tri F B B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0368 :
    K (tri F F (tri B B (tri B B F))) (tri F B (tri B B (tri T B F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0554 :
    K (tri B T (tri T T (tri T T T))) (tri T T (tri T F (tri T T T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0319 :
    K (tri B T (tri B F (tri T T T))) (tri B T (tri B T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0377 :
    K (tri B T (tri F F (tri F F T))) (tri B F (tri F F (tri B F T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0037 :
    K (tri F B (tri T T (tri T F F))) (tri F T (tri T T (tri F F F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0338 :
    K (tri F T (tri T T (tri B B B))) (tri T T (tri T B (tri B B B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0156 :
    K (tri B F (tri T T (tri T B F))) (tri B T (tri T T (tri B B F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0449 :
    K (tri B F (tri F F (tri B F T))) (tri F F (tri F T (tri B F T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0418 :
    K (tri F F (tri T B (tri T T T))) (tri F F (tri T T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0019 :
    K (tri T B (tri B B (tri T B B))) (tri B B (tri B F (tri T B B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0238 :
    K (tri F B (tri B B (tri F B F))) (tri B B (tri B T (tri F B F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0453 :
    K (tri B F (tri F F (tri T B F))) (tri F F (tri F T (tri T B F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0456 :
    K (tri B F (tri F F (tri T F B))) (tri F F (tri F T (tri T F B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.rev3_TFB :
    K (tri T T (tri T B (tri B B (tri T T T)))) (tri B B (tri B F (tri F F (tri T T T)))) :=
    Root.B3F3_F3T3_2 pushM pullM sym nest tsen trans eTBF _

theorem ChiKernel.chi7_0566 :
    K (tri B T (tri T T (tri F F T))) (tri T T (tri T F (tri F F T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0640 :
    K (tri B F (tri F B (tri F F F))) (tri B F (tri F F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0021 :
    K (tri T B (tri B B (tri T B F))) (tri B B (tri B F (tri T B F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0468 :
    K (tri T F (tri B B (tri B T T))) (tri T B (tri B B (tri T T T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0614 :
    K (tri B F (tri T F (tri F F F))) (tri B F (tri F F (tri F B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0439 :
    K (tri B F (tri F F (tri F B T))) (tri F F (tri F T (tri F B T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0196 :
    K (tri T F (tri B B (tri F F F))) (tri T F (tri B F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0537 :
    K (tri B T (tri F F (tri B B B))) (tri B T (tri F B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0234 :
    K (tri F B (tri B B (tri T B B))) (tri B B (tri B T (tri T B B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0081 :
    K (tri B B (tri T B (tri B B T))) (tri B B (tri B B (tri B F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0251 :
    K (tri T B (tri F F (tri F B F))) (tri T F (tri F F (tri T B F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0597 :
    K (tri T T (tri B T (tri T T F))) (tri T T (tri T T (tri T F F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0045 :
    K (tri F B (tri T T (tri T B B))) (tri F T (tri T T (tri F B B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0500 :
    K (tri F F (tri B F (tri F F B))) (tri F F (tri F F (tri F T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0617 :
    K (tri B T (tri F B (tri B B B))) (tri B T (tri B B (tri B T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0507 :
    K (tri B F (tri T B (tri B B F))) (tri B F (tri B B (tri B F F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0532 :
    K (tri B F (tri F B (tri T T T))) (tri B F (tri F T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0057 :
    K (tri T T (tri T B (tri B B T))) (tri T T (tri B B (tri B F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0264 :
    K (tri B T (tri B B (tri B B F))) (tri B B (tri B B (tri F B F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0295 :
    K (tri B B (tri F B (tri B B B))) (tri B B (tri B B (tri B T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0422 :
    K (tri F T (tri B B (tri T T T))) (tri F T (tri B T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0110 :
    K (tri T F (tri F F (tri B B T))) (tri F F (tri F B (tri B B T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.rev3_FFB :
    K (tri F F (tri F F (tri F F (tri B B B)))) (tri B B (tri B F (tri F F (tri F F F)))) :=
  @Tristar3.Hosts.ret_F_B Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eFTB eTFB eTBF (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0496 :
    K (tri F B (tri F T (tri T T T))) (tri F B (tri T T (tri T B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0596 :
    K (tri T T (tri B T (tri T T T))) (tri T T (tri T T (tri T F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0269 :
    K (tri B T (tri B B (tri B T B))) (tri B B (tri B B (tri F T B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0417 :
    K (tri F B (tri F B (tri T T T))) (tri F B (tri F T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0402 :
    K (tri B T (tri T B (tri B B B))) (tri B T (tri B B (tri B F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0424 :
    K (tri B F (tri F T (tri F F F))) (tri B F (tri F F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0546 :
    K (tri B T (tri T T (tri B F B))) (tri T T (tri T F (tri B F B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0302 :
    K (tri T B (tri B B (tri F F F))) (tri T B (tri B F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0063 :
    K (tri T F (tri B F (tri F F B))) (tri T F (tri F F (tri F T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0306 :
    K (tri T F (tri F B (tri F F F))) (tri T F (tri F F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0208 :
    K (tri B F (tri F F (tri T T T))) (tri B F (tri F T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0150 :
    K (tri F B (tri F F (tri F B T))) (tri F F (tri F F (tri T B T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0086 :
    K (tri T B (tri B T (tri F F F))) (tri T B (tri B F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0619 :
    K (tri B B (tri B T (tri T T B))) (tri B B (tri T T (tri T F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0509 :
    K (tri B T (tri F T (tri T T F))) (tri B T (tri T T (tri T B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0378 :
    K (tri B T (tri F F (tri F F F))) (tri B F (tri F F (tri B F F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0349 :
    K (tri F T (tri T T (tri T T F))) (tri T T (tri T B (tri T T F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0443 :
    K (tri B F (tri F F (tri B T F))) (tri F F (tri F T (tri B T F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0460 :
    K (tri T F (tri B B (tri B B B))) (tri T B (tri B B (tri T B B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.rev2_BF (w : Word) :
    K (tri B B (tri B T (tri T T w))) (tri F F (tri F B (tri B B w))) :=
  @Tristar3.hub6_yyyzzz Word tri F B T K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b T d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFBT) w

theorem ChiKernel.chi7_0178 :
    K (tri F T (tri F B (tri B B T))) (tri F T (tri B B (tri B T T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0646 :
    K (tri B B (tri T F (tri T T T))) (tri B B (tri T T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0174 :
    K (tri F B (tri B T (tri T T T))) (tri F B (tri T T (tri T F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0438 :
    K (tri B F (tri F F (tri F T F))) (tri F F (tri F T (tri F T F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0634 :
    K (tri F F (tri T F (tri T T T))) (tri F F (tri T T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0637 :
    K (tri F T (tri F B (tri F F F))) (tri F T (tri F F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0239 :
    K (tri F B (tri B B (tri F B B))) (tri B B (tri B T (tri F B B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi5_0020 :
    K (tri F T (tri T T B)) (tri T T (tri T B B)) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0166 :
    K (tri T B (tri F B (tri B B T))) (tri T B (tri B B (tri B T T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0315 :
    K (tri F T (tri T F (tri T T T))) (tri F T (tri T T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0521 :
    K (tri T F (tri T B (tri T T T))) (tri T F (tri T T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0078 :
    K (tri B T (tri B F (tri F F B))) (tri B T (tri F F (tri F T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0192 :
    K (tri T T (tri B F (tri T T T))) (tri T T (tri B T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0291 :
    K (tri B F (tri B T (tri T T B))) (tri B F (tri T T (tri T F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0352 :
    K (tri T B (tri T T (tri T B B))) (tri T T (tri T T (tri F B B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0649 :
    K (tri T T (tri T T (tri T T T))) (tri F F (tri F F (tri F F T))) :=
  sym _ _ (@Tristar3.BackChains.kS7 Word tri T B F K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBFT eTFB eFTB eBTF eFBT eTBF (Tristar3.PreludeLines.meet_of sym trans) nest)

theorem ChiKernel.rev3_FBT :
    K (tri F F (tri F T (tri T T (tri F F F)))) (tri T T (tri T B (tri B B (tri F F F)))) :=
    Root.B3F3_F3T3_2 pushM pullM sym nest tsen trans eFTB _

theorem ChiKernel.chi7_0512 :
    K (tri B B (tri B F (tri F F B))) (tri B B (tri F F (tri F T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0459 :
    K (tri B F (tri F F (tri T T T))) (tri F F (tri F T (tri T T T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0397 :
    K (tri B F (tri B F (tri F F B))) (tri B F (tri F F (tri F T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.rev3_TBF :
    K (tri T T (tri T F (tri F F (tri T T T)))) (tri F F (tri F B (tri B B (tri T T T)))) :=
    Root.B3F3_F3T3_2 pushM pullM sym nest tsen trans eTFB _

theorem ChiKernel.chi7_0345 :
    K (tri F T (tri T T (tri T B F))) (tri T T (tri T B (tri T B F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi5_0006 :
    K (tri B F (tri B B B)) (tri B B (tri B B T)) :=
  @Tristar3.ThmEN1.t0003 Word tri F T B K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eTBF eFBT eBFT eTFB eBTF eFTB (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0564 :
    K (tri B T (tri T T (tri F B T))) (tri T T (tri T F (tri F B T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0020 :
    K (tri T B (tri B B (tri T B T))) (tri B B (tri B F (tri T B T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0088 :
    K (tri T F (tri B B (tri T T T))) (tri T F (tri B T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0433 :
    K (tri B F (tri F F (tri F F F))) (tri F F (tri F T (tri F F F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0571 :
    K (tri T F (tri T T (tri T T B))) (tri T T (tri T T (tri B T B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0527 :
    K (tri F F (tri F T (tri F F F))) (tri F F (tri F F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0488 :
    K (tri T T (tri B F (tri F F B))) (tri T T (tri F F (tri F T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0018 :
    K (tri T B (tri B B (tri B F F))) (tri B B (tri B F (tri B F F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0392 :
    K (tri F F (tri F T (tri T T B))) (tri F F (tri T T (tri T B B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0396 :
    K (tri F T (tri B F (tri F F F))) (tri F T (tri F F (tri F T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0265 :
    K (tri B T (tri B B (tri B F T))) (tri B B (tri B B (tri F F T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0301 :
    K (tri T B (tri F T (tri B B B))) (tri T B (tri F B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0243 :
    K (tri F B (tri B B (tri F F F))) (tri B B (tri B T (tri F F F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0612 :
    K (tri F T (tri T F (tri F F B))) (tri F T (tri F F (tri F B B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0375 :
    K (tri B T (tri F F (tri F B T))) (tri B F (tri F F (tri B B T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0082 :
    K (tri T T (tri T T (tri F F F))) (tri T T (tri T F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0420 :
    K (tri F F (tri B T (tri F F F))) (tri F F (tri B F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.rev3_BBB :
    K (tri B B (tri B B (tri B B (tri B B B)))) (tri B B (tri B B (tri B B (tri B B B)))) :=
    Core.refl pushM pullM sym nest tsen trans _

theorem ChiKernel.chi7_0413 :
    K (tri T F (tri T T (tri F F F))) (tri T F (tri T F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0223 :
    K (tri F B (tri B B (tri B T F))) (tri B B (tri B T (tri B T F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0636 :
    K (tri F F (tri B B (tri F F F))) (tri F F (tri B F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0031 :
    K (tri T T (tri F F (tri F F T))) (tri T F (tri F F (tri B F T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0288 :
    K (tri F T (tri B T (tri T T B))) (tri F T (tri T T (tri T F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0012 :
    K (tri T B (tri B B (tri B T B))) (tri B B (tri B F (tri B T B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0486 :
    K (tri B B (tri T T (tri T F F))) (tri B T (tri T T (tri F F F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0389 :
    K (tri F B (tri T B (tri B B F))) (tri F B (tri B B (tri B F F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0578 :
    K (tri F T (tri B B (tri B T F))) (tri F B (tri B B (tri F T F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi5_0031 :
    K (tri B T (tri T T B)) (tri T T (tri T F B)) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0444 :
    K (tri B F (tri F F (tri B T B))) (tri F F (tri F T (tri B T B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0350 :
    K (tri F T (tri T T (tri T T B))) (tri T T (tri T B (tri T T B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi5_0035 :
    K (tri F T (tri B B B)) (tri F B (tri B B F)) :=
  @Tristar3.ThmEN1.t0004 Word tri T B F K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBFT eTFB eFTB eBTF eFBT eTBF (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0499 :
    K (tri F F (tri B F (tri F F F))) (tri F F (tri F F (tri F T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0525 :
    K (tri F B (tri F F (tri B B B))) (tri F B (tri F B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0003 :
    K (tri T B (tri B B (tri F F T))) (tri B B (tri B F (tri F F T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0598 :
    K (tri T B (tri T F (tri F F T))) (tri T B (tri F F (tri F B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0400 :
    K (tri B T (tri T B (tri B B T))) (tri B T (tri B B (tri B F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0372 :
    K (tri B T (tri F F (tri F T B))) (tri B F (tri F F (tri B T B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0369 :
    K (tri F F (tri B B (tri B B B))) (tri F B (tri B B (tri T B B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0212 :
    K (tri B T (tri T F (tri T T T))) (tri B T (tri T T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0497 :
    K (tri F B (tri F T (tri T T F))) (tri F B (tri T T (tri T B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0503 :
    K (tri F T (tri T B (tri B B T))) (tri F T (tri B B (tri B F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0335 :
    K (tri F T (tri T T (tri B T F))) (tri T T (tri T B (tri B T F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0627 :
    K (tri T B (tri T T (tri B B B))) (tri T B (tri T B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0245 :
    K (tri T B (tri F F (tri F F B))) (tri T F (tri F F (tri T F B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0544 :
    K (tri B T (tri T T (tri B F T))) (tri T T (tri T F (tri B F T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0059 :
    K (tri T B (tri F T (tri T T T))) (tri T B (tri T T (tri T B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0186 :
    K (tri B T (tri B T (tri T T T))) (tri B T (tri T T (tri T F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0548 :
    K (tri B T (tri T T (tri B T B))) (tri T T (tri T F (tri B T B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0175 :
    K (tri F F (tri T F (tri F F B))) (tri F F (tri F F (tri F B B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0085 :
    K (tri T B (tri F F (tri B B B))) (tri T B (tri F B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0321 :
    K (tri B T (tri F B (tri F F F))) (tri B T (tri F F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0642 :
    K (tri B F (tri T T (tri B B B))) (tri B F (tri T B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0222 :
    K (tri F B (tri B B (tri B F B))) (tri B B (tri B T (tri B F B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.rev3_BTF :
    K (tri B B (tri B F (tri F F (tri B B B)))) (tri F F (tri F T (tri T T (tri B B B)))) :=
    Root.B3F3_F3T3_2 pushM pullM sym nest tsen trans eBFT _

theorem ChiKernel.chi7_0157 :
    K (tri B F (tri T T (tri T F T))) (tri B T (tri T T (tri B F T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0283 :
    K (tri F F (tri F B (tri B B B))) (tri F F (tri B B (tri B T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0253 :
    K (tri F F (tri T T (tri T T T))) (tri F T (tri T T (tri B T T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0312 :
    K (tri F F (tri B T (tri B B B))) (tri F F (tri B B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0267 :
    K (tri B T (tri B B (tri B F B))) (tri B B (tri B B (tri F F B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0573 :
    K (tri T F (tri T T (tri T T F))) (tri T T (tri T T (tri B T F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0089 :
    K (tri T F (tri T F (tri B B B))) (tri T F (tri T B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0051 :
    K (tri B F (tri B B (tri B B T))) (tri B B (tri B B (tri T B T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0347 :
    K (tri F T (tri T T (tri T F F))) (tri T T (tri T B (tri T F F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0376 :
    K (tri B T (tri F F (tri F F B))) (tri B F (tri F F (tri B F B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0425 :
    K (tri B F (tri B B (tri T T T))) (tri B F (tri B T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0559 :
    K (tri B T (tri T T (tri F T T))) (tri T T (tri T F (tri F T T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0148 :
    K (tri F B (tri F F (tri F B F))) (tri F F (tri F F (tri T B F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0029 :
    K (tri T T (tri F F (tri F B T))) (tri T F (tri F F (tri B B T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0074 :
    K (tri B F (tri F T (tri T T T))) (tri B F (tri T T (tri T B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0033 :
    K (tri T T (tri F F (tri F F B))) (tri T F (tri F F (tri B F B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0017 :
    K (tri T B (tri B B (tri B F T))) (tri B B (tri B F (tri B F T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.rev3_FBF :
    K (tri F F (tri F T (tri T T (tri B B B)))) (tri F F (tri F B (tri B B (tri F F F)))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _))))))))

theorem ChiKernel.chi7_0154 :
    K (tri B F (tri T T (tri T B B))) (tri B T (tri T T (tri B B B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0502 :
    K (tri F T (tri T B (tri B B B))) (tri F T (tri B B (tri B F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0200 :
    K (tri F B (tri T F (tri T T T))) (tri F B (tri T T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0309 :
    K (tri F B (tri F B (tri F F F))) (tri F B (tri F F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0087 :
    K (tri T B (tri T B (tri T T T))) (tri T B (tri T T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0331 :
    K (tri F T (tri T T (tri F B T))) (tri T T (tri T B (tri F B T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0505 :
    K (tri B F (tri T B (tri B B B))) (tri B F (tri B B (tri B F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0362 :
    K (tri F F (tri B B (tri B F B))) (tri F B (tri B B (tri T F B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0191 :
    K (tri T T (tri F B (tri F F F))) (tri T T (tri F F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0224 :
    K (tri F B (tri B B (tri B T B))) (tri B B (tri B T (tri B T B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0113 :
    K (tri T F (tri F F (tri B F F))) (tri F F (tri F B (tri B F F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0462 :
    K (tri T F (tri B B (tri B B F))) (tri T B (tri B B (tri T B F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0053 :
    K (tri B F (tri B B (tri B F T))) (tri B B (tri B B (tri T F T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0039 :
    K (tri F B (tri T T (tri T F T))) (tri F T (tri T T (tri F F T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0489 :
    K (tri T T (tri B F (tri F F T))) (tri T T (tri F F (tri F T T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0535 :
    K (tri B T (tri B T (tri F F F))) (tri B T (tri B F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0287 :
    K (tri F T (tri B T (tri T T F))) (tri F T (tri T T (tri T F F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0563 :
    K (tri B T (tri T T (tri F B B))) (tri T T (tri T F (tri F B B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi5_0007 :
    K (tri T F (tri F F B)) (tri F F (tri F B B)) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0244 :
    K (tri T B (tri F F (tri F F F))) (tri T F (tri F F (tri T F F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0534 :
    K (tri B F (tri T T (tri F F F))) (tri B F (tri T F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.rev2_TB (w : Word) :
    K (tri T T (tri T F (tri F F w))) (tri B B (tri B T (tri T T w))) :=
  @Tristar3.hub6_yyyzzz Word tri B T F K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b F d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBTF) w

theorem ChiKernel.chi7_0475 :
    K (tri F T (tri F F (tri F B T))) (tri F F (tri F F (tri B B T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0477 :
    K (tri F T (tri F F (tri F B B))) (tri F F (tri F F (tri B B B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0485 :
    K (tri B B (tri T T (tri T F T))) (tri B T (tri T T (tri F F T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.rev3_BFF :
    K (tri B B (tri B T (tri T T (tri T T T)))) (tri F F (tri F F (tri F F (tri B B B)))) :=
    sym _ _ (Root.B6F3_F3T6 pushM pullM sym nest tsen trans eFBT eBFT eBTF eTFB eTBF)

theorem ChiKernel.chi7_0071 :
    K (tri F T (tri F T (tri T T T))) (tri F T (tri T T (tri T B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0388 :
    K (tri F B (tri T B (tri B B T))) (tri F B (tri B B (tri B F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0618 :
    K (tri B T (tri F B (tri B B T))) (tri B T (tri B B (tri B T T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0414 :
    K (tri T F (tri F B (tri T T T))) (tri T F (tri F T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0146 :
    K (tri F B (tri F F (tri F T F))) (tri F F (tri F F (tri T T F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi5_0010 :
    K (tri T T (tri B B B)) (tri T B (tri B B F)) :=
  @Tristar3.ThmEN1.t0001 Word tri B F T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eFTB eBTF eTBF eFBT eTFB eBFT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0530 :
    K (tri F T (tri B F (tri B B B))) (tri F T (tri B B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0602 :
    K (tri T F (tri F B (tri B B B))) (tri T F (tri B B (tri B T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0657 :
    K (tri F F (tri F F (tri F F B))) (tri B B (tri B B (tri B B B))) :=
  @Tristar3.BackChains.kS7 Word tri B T F K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eTFB eBFT eFBT eTBF eFTB eBTF (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0407 :
    K (tri T T (tri F F (tri B B B))) (tri T T (tri F B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.cubetw_FT (w : Word) :
    K (tri F F (tri F T (tri T T (tri T T (tri T T (tri T T w)))))) (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F w)))))) :=
    sym _ _ (Root.B9F3_F3T9_2 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0259 :
    K (tri F F (tri T T (tri T F B))) (tri F T (tri T T (tri B F B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0437 :
    K (tri B F (tri F F (tri F T T))) (tri F F (tri F T (tri F T T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0185 :
    K (tri B T (tri B T (tri T T B))) (tri B T (tri T T (tri T F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0054 :
    K (tri B F (tri B B (tri B F F))) (tri B B (tri B B (tri T F F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0647 :
    K (tri B B (tri F T (tri B B B))) (tri B B (tri F B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0112 :
    K (tri T F (tri F F (tri B F T))) (tri F F (tri F B (tri B F T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0140 :
    K (tri T T (tri B B (tri B T T))) (tri T B (tri B B (tri F T T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0561 :
    K (tri B T (tri T T (tri F T B))) (tri T T (tri T F (tri F T B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0116 :
    K (tri T F (tri F F (tri B T B))) (tri F F (tri F B (tri B T B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0257 :
    K (tri F F (tri T T (tri T B B))) (tri F T (tri T T (tri B B B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0466 :
    K (tri T F (tri B B (tri B T F))) (tri T B (tri B B (tri T T F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0547 :
    K (tri B T (tri T T (tri B T F))) (tri T T (tri T F (tri B T F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0550 :
    K (tri B T (tri T T (tri T F F))) (tri T T (tri T F (tri T F F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0603 :
    K (tri T F (tri F B (tri B B T))) (tri T F (tri B B (tri B T T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0119 :
    K (tri T F (tri F F (tri T F B))) (tri F F (tri F B (tri T F B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0514 :
    K (tri T T (tri T F (tri B B B))) (tri T T (tri T B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0299 :
    K (tri T T (tri F F (tri T T T))) (tri T T (tri F T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0313 :
    K (tri F T (tri F T (tri B B B))) (tri F T (tri F B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0109 :
    K (tri T F (tri F F (tri B B B))) (tri F F (tri F B (tri B B B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0310 :
    K (tri F F (tri T B (tri F F F))) (tri F F (tri T F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0348 :
    K (tri F T (tri T T (tri T F B))) (tri T T (tri T B (tri T F B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0613 :
    K (tri B F (tri T F (tri F F T))) (tri B F (tri F F (tri F B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0298 :
    K (tri T T (tri T B (tri F F F))) (tri T T (tri T F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0635 :
    K (tri F F (tri F T (tri B B B))) (tri F F (tri F B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0327 :
    K (tri F T (tri T T (tri F F T))) (tri T T (tri T B (tri F F T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0342 :
    K (tri F T (tri T T (tri B F F))) (tri T T (tri T B (tri B F F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0653 :
    K (tri F B (tri B B (tri B B B))) (tri F F (tri F F (tri F F F))) :=
  Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _

theorem ChiKernel.chi7_0495 :
    K (tri T F (tri F T (tri T T B))) (tri T F (tri T T (tri T B B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0167 :
    K (tri T B (tri F B (tri B B F))) (tri T B (tri B B (tri B T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0151 :
    K (tri F B (tri F F (tri F F B))) (tri F F (tri F F (tri T F B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0429 :
    K (tri B T (tri F B (tri T T T))) (tri B T (tri F T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0616 :
    K (tri B T (tri F B (tri B B F))) (tri B T (tri B B (tri B T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0026 :
    K (tri T B (tri B B (tri T T B))) (tri B B (tri B F (tri T T B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0423 :
    K (tri F T (tri T F (tri B B B))) (tri F T (tri T B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0446 :
    K (tri B F (tri F F (tri B B B))) (tri F F (tri F T (tri B B B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0484 :
    K (tri B B (tri T T (tri T F B))) (tri B T (tri T T (tri F F B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0048 :
    K (tri B F (tri B B (tri B T B))) (tri B B (tri B B (tri T T B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0093 :
    K (tri F B (tri F T (tri F F F))) (tri F B (tri F F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0337 :
    K (tri F T (tri T T (tri B B F))) (tri T T (tri T B (tri B B F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0173 :
    K (tri F B (tri B T (tri T T B))) (tri F B (tri T T (tri T F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi5_0027 :
    K (tri B F (tri F F T)) (tri F F (tri F T T)) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0164 :
    K (tri T T (tri T F (tri F F T))) (tri T T (tri F F (tri F B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0062 :
    K (tri T F (tri B F (tri F F F))) (tri T F (tri F F (tri F T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0579 :
    K (tri F T (tri B B (tri B T B))) (tri F B (tri B B (tri F T B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.rev2_BT (w : Word) :
    K (tri B B (tri B F (tri F F w))) (tri T T (tri T B (tri B B w))) :=
  @Tristar3.hub6_yyyzzz Word tri T B F K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b F d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTBF) w

theorem ChiKernel.chi7_0282 :
    K (tri F B (tri T F (tri F F T))) (tri F B (tri F F (tri F B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0286 :
    K (tri F T (tri B T (tri T T T))) (tri F T (tri T T (tri T F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0038 :
    K (tri F B (tri T T (tri T F B))) (tri F T (tri T T (tri F F B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0111 :
    K (tri T F (tri F F (tri B B F))) (tri F F (tri F B (tri B B F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0206 :
    K (tri F T (tri B T (tri B B B))) (tri F T (tri B B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0656 :
    K (tri F F (tri F F (tri F F F))) (tri B B (tri B B (tri B B F))) :=
  sym _ _ (@Tristar3.BackChains.kS7 Word tri F T B K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eTBF eFBT eBFT eTFB eBTF eFTB (Tristar3.PreludeLines.meet_of sym trans) nest)

theorem ChiKernel.chi7_0141 :
    K (tri T T (tri B B (tri B T F))) (tri T B (tri B B (tri F T F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0250 :
    K (tri T B (tri F F (tri F B T))) (tri T F (tri F F (tri T B T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0354 :
    K (tri T B (tri T T (tri T B F))) (tri T T (tri T T (tri F B F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi5_0029 :
    K (tri F T (tri F F F)) (tri F F (tri F F B)) :=
  @Tristar3.ThmEN1.t0003 Word tri T B F K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBFT eTFB eFTB eBTF eFBT eTBF (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0436 :
    K (tri B F (tri F F (tri F T B))) (tri F F (tri F T (tri F T B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0409 :
    K (tri T B (tri F T (tri F F F))) (tri T B (tri F F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0132 :
    K (tri T F (tri F F (tri F B T))) (tri F F (tri F B (tri F B T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0587 :
    K (tri B B (tri F F (tri F B T))) (tri B F (tri F F (tri T B T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0190 :
    K (tri T T (tri T T (tri B B B))) (tri T T (tri T B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0358 :
    K (tri T B (tri T T (tri T T F))) (tri T T (tri T T (tri F T F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0567 :
    K (tri B T (tri T T (tri F F F))) (tri T T (tri T F (tri F F F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi5_0015 :
    K (tri F B (tri B B F)) (tri B B (tri B T F)) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0458 :
    K (tri B F (tri F F (tri T T B))) (tri F F (tri F T (tri T T B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0276 :
    K (tri T B (tri B T (tri T T B))) (tri T B (tri T T (tri T F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0610 :
    K (tri F T (tri T F (tri F F T))) (tri F T (tri F F (tri F B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.cubetw_TB (w : Word) :
    K (tri T T (tri T B (tri B B (tri B B (tri B B (tri B B w)))))) (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T w)))))) :=
    sym _ _ (Root.B9F3_F3T9_2 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0047 :
    K (tri B F (tri B B (tri B T F))) (tri B B (tri B B (tri T T F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0142 :
    K (tri T T (tri B B (tri B B T))) (tri T B (tri B B (tri F B T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0569 :
    K (tri T F (tri T T (tri T F B))) (tri T T (tri T T (tri B F B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0240 :
    K (tri F B (tri B B (tri F B T))) (tri B B (tri B T (tri F B T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi5_0034 :
    K (tri T F (tri T T T)) (tri T T (tri T T B)) :=
  @Tristar3.ThmEN1.t0003 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0072 :
    K (tri F T (tri F T (tri T T F))) (tri F T (tri T T (tri T B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.rev3_FFF :
    K (tri F F (tri F F (tri F F (tri F F F)))) (tri F F (tri F F (tri F F (tri F F F)))) :=
    Core.refl pushM pullM sym nest tsen trans _

theorem ChiKernel.chi7_0106 :
    K (tri B B (tri T T (tri F F F))) (tri B B (tri T F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0065 :
    K (tri F B (tri B F (tri F F F))) (tri F B (tri F F (tri F T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0242 :
    K (tri F B (tri B B (tri F F T))) (tri B B (tri B T (tri F F T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0624 :
    K (tri T T (tri B B (tri F F F))) (tri T T (tri B F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0471 :
    K (tri F T (tri F F (tri F F T))) (tri F F (tri F F (tri B F T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.rev3_BFB :
    K (tri B B (tri B T (tri T T (tri F F F)))) (tri B B (tri B F (tri F F (tri B B B)))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _))))))))

theorem ChiKernel.rev3_BBF :
    K (tri B B (tri B B (tri B B (tri F F F)))) (tri F F (tri F B (tri B B (tri B B B)))) :=
  @Tristar3.Hosts.ret_B_F Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eFTB eTFB eTBF (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0606 :
    K (tri F B (tri F B (tri B B T))) (tri F B (tri B B (tri B T T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0363 :
    K (tri F F (tri B B (tri B F T))) (tri F B (tri B B (tri T F T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0330 :
    K (tri F T (tri T T (tri F T F))) (tri T T (tri T B (tri F T F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0107 :
    K (tri B B (tri F B (tri T T T))) (tri B B (tri F T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0165 :
    K (tri T T (tri T F (tri F F F))) (tri T T (tri F F (tri F B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0464 :
    K (tri T F (tri B B (tri B F F))) (tri T B (tri B B (tri T F F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0064 :
    K (tri F B (tri B F (tri F F T))) (tri F B (tri F F (tri F T T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0023 :
    K (tri T B (tri B B (tri T F F))) (tri B B (tri B F (tri T F F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0478 :
    K (tri B B (tri T T (tri T T T))) (tri B T (tri T T (tri F T T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0589 :
    K (tri B B (tri F F (tri F F T))) (tri B F (tri F F (tri T F T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0210 :
    K (tri B F (tri T B (tri F F F))) (tri B F (tri T F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0404 :
    K (tri B B (tri F T (tri T T B))) (tri B B (tri T T (tri T B B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0380 :
    K (tri T T (tri F T (tri T T B))) (tri T T (tri T T (tri T B B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0101 :
    K (tri B F (tri B T (tri F F F))) (tri B F (tri B F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0262 :
    K (tri B T (tri B B (tri B B B))) (tri B B (tri B B (tri F B B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0628 :
    K (tri T F (tri B T (tri B B B))) (tri T F (tri B B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0340 :
    K (tri F T (tri T T (tri B F B))) (tri T T (tri T B (tri B F B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0293 :
    K (tri B T (tri T F (tri F F B))) (tri B T (tri F F (tri F B B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0333 :
    K (tri F T (tri T T (tri F B B))) (tri T T (tri T B (tri F B B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

theorem ChiKernel.chi7_0529 :
    K (tri F T (tri F B (tri T T T))) (tri F T (tri F T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0595 :
    K (tri T T (tri B T (tri T T B))) (tri T T (tri T T (tri T F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0068 :
    K (tri F F (tri T B (tri B B B))) (tri F F (tri B B (tri B F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0382 :
    K (tri T B (tri B F (tri F F B))) (tri T B (tri F F (tri F T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi5_0001 :
    K (tri T B (tri B B F)) (tri B B (tri B F F)) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0131 :
    K (tri T F (tri F F (tri F B B))) (tri F F (tri F B (tri F B B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.rev3_TTB :
    K (tri T T (tri T T (tri T T (tri B B B)))) (tri B B (tri B T (tri T T (tri T T T)))) :=
  @Tristar3.Hosts.ret_T_B Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eFTB eBFT eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0225 :
    K (tri F B (tri B B (tri B T T))) (tri B B (tri B T (tri B T T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.rev2_FF (w : Word) :
    K (tri F F (tri F F (tri F F w))) (tri F F (tri F F (tri F F w))) :=
    Core.refl pushM pullM sym nest tsen trans _

theorem ChiKernel.chi7_0179 :
    K (tri F T (tri F B (tri B B F))) (tri F T (tri B B (tri B T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0551 :
    K (tri B T (tri T T (tri T F B))) (tri T T (tri T F (tri T F B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi5_0018 :
    K (tri B T (tri B B B)) (tri B B (tri B B F)) :=
  @Tristar3.ThmEN1.t0003 Word tri T F B K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eFBT eTBF eBTF eFTB eBFT eTFB (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0115 :
    K (tri T F (tri F F (tri B T F))) (tri F F (tri F B (tri B T F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0169 :
    K (tri T F (tri B T (tri T T F))) (tri T F (tri T T (tri T F F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0176 :
    K (tri F F (tri T F (tri F F T))) (tri F F (tri F F (tri F B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0195 :
    K (tri T B (tri T B (tri F F F))) (tri T B (tri T F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0556 :
    K (tri B T (tri T T (tri T B T))) (tri T T (tri T F (tri T B T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0455 :
    K (tri B F (tri F F (tri T F F))) (tri F F (tri F T (tri T F F))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi5_0013 :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBFT eBTF eTBF

theorem ChiKernel.chi7_0278 :
    K (tri T F (tri T F (tri F F B))) (tri T F (tri F F (tri F B B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0143 :
    K (tri T T (tri B B (tri B B F))) (tri T B (tri B B (tri F B F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0022 :
    K (tri T B (tri B B (tri T F T))) (tri B B (tri B F (tri T F T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTBF _)

theorem ChiKernel.chi7_0079 :
    K (tri B B (tri T B (tri B B F))) (tri B B (tri B B (tri B F F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0060 :
    K (tri T B (tri F T (tri T T F))) (tri T B (tri T T (tri T B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0441 :
    K (tri B F (tri F F (tri F B B))) (tri F F (tri F T (tri F B B))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0518 :
    K (tri T B (tri B F (tri B B B))) (tri T B (tri B B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0549 :
    K (tri B T (tri T T (tri B T T))) (tri T T (tri T F (tri B T T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0199 :
    K (tri F B (tri B B (tri F F F))) (tri F B (tri B F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0504 :
    K (tri F T (tri T B (tri B B F))) (tri F T (tri B B (tri B F F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi5_0033 :
    K (tri B T (tri T T F)) (tri T T (tri T F F)) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _)

theorem ChiKernel.chi7_0307 :
    K (tri F B (tri B F (tri T T T))) (tri F B (tri B T (tri T T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0296 :
    K (tri B B (tri F B (tri B B T))) (tri B B (tri B B (tri B T T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0639 :
    K (tri F T (tri T T (tri B B B))) (tri F T (tri T B (tri B B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0249 :
    K (tri T B (tri F F (tri F T F))) (tri T F (tri F F (tri T T F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi5_0004 :
    K (tri T T (tri F F F)) (tri T F (tri F F B)) :=
  @Tristar3.ThmEN1.t0001 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ChiKernel.chi7_0290 :
    K (tri B F (tri B T (tri T T F))) (tri B F (tri T T (tri T F F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0467 :
    K (tri T F (tri B B (tri B T B))) (tri T B (tri B B (tri T T B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.cubelap_F (w : Word) :
    K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  @Tristar3.HostBonds.refl_F Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eBFT eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem ChiKernel.chi7_0379 :
    K (tri T T (tri F T (tri T T F))) (tri T T (tri T T (tri T B F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0629 :
    K (tri T F (tri T B (tri F F F))) (tri T F (tri T F (tri F F T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0070 :
    K (tri F T (tri F T (tri T T B))) (tri F T (tri T T (tri T B B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0536 :
    K (tri B T (tri T B (tri T T T))) (tri B T (tri T T (tri T T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0454 :
    K (tri B F (tri F F (tri T F T))) (tri F F (tri F T (tri T F T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0452 :
    K (tri B F (tri F F (tri T B T))) (tri F F (tri F T (tri T B T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eBFT _)

theorem ChiKernel.chi7_0604 :
    K (tri F B (tri F B (tri B B F))) (tri F B (tri B B (tri B T F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.refl (u : Word) :
    K u u :=
  @Tristar3.ChiKernel.refl Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest u

theorem ChiKernel.chi7_0539 :
    K (tri B B (tri F T (tri F F F))) (tri B B (tri F F (tri F F B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0067 :
    K (tri F F (tri T B (tri B B F))) (tri F F (tri B B (tri B F F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0480 :
    K (tri B B (tri T T (tri T T B))) (tri B T (tri T T (tri F T B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0582 :
    K (tri F T (tri B B (tri B B T))) (tri F B (tri B B (tri F B T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0470 :
    K (tri F T (tri F F (tri F F B))) (tri F F (tri F F (tri B F B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0220 :
    K (tri F B (tri B B (tri B F T))) (tri B B (tri B T (tri B F T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFBT _)

theorem ChiKernel.chi7_0139 :
    K (tri T T (tri B B (tri B T B))) (tri T B (tri B B (tri F T B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0035 :
    K (tri T T (tri F F (tri F T B))) (tri T F (tri F F (tri B T B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0122 :
    K (tri T F (tri F F (tri T T T))) (tri F F (tri F B (tri T T T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eTFB _)

theorem ChiKernel.chi7_0183 :
    K (tri B F (tri F B (tri B B B))) (tri B F (tri B B (tri B T B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))

theorem ChiKernel.chi7_0412 :
    K (tri T F (tri B F (tri B B B))) (tri T F (tri B B (tri B B T))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)

theorem ChiKernel.chi7_0577 :
    K (tri F T (tri B B (tri B T T))) (tri F B (tri B B (tri F T T))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))

theorem ChiKernel.chi7_0339 :
    K (tri F T (tri T T (tri B B T))) (tri T T (tri T B (tri B B T))) :=
    sym _ _ (Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _)

end

end Restated
end Tristar3
