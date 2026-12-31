module

prelude
public import Core
public import Exchanges
public import Frame
public import Parts
public import Q6
public import SixRead

/-! Theorems over the twelve lines of the prelude. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000

namespace Tristar3
namespace Restated

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eTBF eFBT

theorem RG.Six.p2_yyyxxxyyyzzz (W : Word) :
    K (tri F F (tri F T (tri T T (tri F F (tri F B (tri B B W)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T W)))))) :=
  @Tristar3.RG.Six.p2_yyyxxxyyyzzz Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eFTB eTFB eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest W

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF

theorem RG.Six.hub6_yyyyyy (W : Word) :
    K (tri F F (tri F F (tri F F W))) (tri T T (tri T T (tri T T W))) :=
  @Tristar3.RG.Six.hub6_yyyyyy Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eBFT eTBF (Tristar3.PreludeLines.meet_of sym trans) nest W

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT

theorem RG.Six.tie_SB_x_y (W : Word) :
    K (tri (tri (tri W T T) T T) T T) (tri (tri (tri W F F) F F) F F) :=
  @Tristar3.RG.Six.tie_SB_x_y Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eFTB eTFB eFBT (Tristar3.PreludeLines.meet_of sym trans) nest W

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eTBF

theorem RG.Six.tie_SF_y_z (W : Word) :
    K (tri F F (tri F F (tri F F W))) (tri B B (tri B B (tri B B W))) :=
  @Tristar3.RG.Six.tie_SF_y_z Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eTFB eTBF (Tristar3.PreludeLines.meet_of sym trans) nest W

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eBFT eFBT

theorem RG.Six.tie_SB_y_z (W : Word) :
    K (tri (tri (tri W F F) F F) F F) (tri (tri (tri W B B) B B) B B) :=
  @Tristar3.RG.Six.tie_SB_y_z Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eFTB eBFT eFBT (Tristar3.PreludeLines.meet_of sym trans) nest W

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF

theorem RG.Six.loop_T'T (W : Word) :
    K (tri F F (tri F T (tri T T (tri T T (tri T F (tri F F W)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T W)))))) :=
  @Tristar3.RG.Six.loop_T'T Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eBFT eTBF (Tristar3.PreludeLines.meet_of sym trans) nest W

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBFT eTBF

theorem RG.Six.hub6_xzzzyy (W : Word) :
    K (tri T B (tri B B (tri F F W))) (tri F F (tri F T (tri T T W))) :=
  @Tristar3.RG.Six.hub6_xzzzyy Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBFT eTBF (Tristar3.PreludeLines.meet_of sym trans) nest W

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri F B T K pushM pullM sym nest tsen trans eFTB

theorem RG.Six.hub6_xxxzzz (W : Word) :
    K (tri T T (tri T B (tri B B W))) (tri F F (tri F T (tri T T W))) :=
  @Tristar3.RG.Six.hub6_xxxzzz Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eFTB (Tristar3.PreludeLines.meet_of sym trans) nest W

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF

theorem RG.Six.tie_SF_x_y (W : Word) :
    K (tri T T (tri T T (tri T T W))) (tri F F (tri F F (tri F F W))) :=
  @Tristar3.RG.Six.tie_SF_x_y Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eBFT eTBF (Tristar3.PreludeLines.meet_of sym trans) nest W

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB

theorem RG.Six.twist_x_yzz (W : Word) :
    K (tri T T (tri T F (tri B B W))) (tri B F (tri F T (tri T T W))) :=
  @Tristar3.RG.Six.twist_x_yzz Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB (Tristar3.PreludeLines.meet_of sym trans) nest W

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT

theorem RG.Six.tie_SF_x_z (W : Word) :
    K (tri T T (tri T T (tri T T W))) (tri B B (tri B B (tri B B W))) :=
  @Tristar3.RG.Six.tie_SF_x_z Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eFTB eTFB eFBT (Tristar3.PreludeLines.meet_of sym trans) nest W

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eTBF

theorem RG.Six.tie_SF_z_y (W : Word) :
    K (tri B B (tri B B (tri B B W))) (tri F F (tri F F (tri F F W))) :=
  @Tristar3.tie_SF_z_x Word tri F T B K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b B d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTFB) (Tristar3.Core.every4 pushM pullM sym nest tsen trans (Tristar3.Frame.mixed_2 pushM pullM sym nest tsen trans (Tristar3.Frame.mixed_2 pushM pullM sym nest tsen trans eTBF eTFB eBTF) eBTF (Tristar3.Frame.mixed_1 pushM pullM sym nest tsen trans eTBF eTFB eBTF))) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTBF) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) T T _ _) W

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eBFT

theorem RG.Six.merge_yx_zy (W : Word) :
    K (tri F F (tri T T (tri T B W))) (tri B B (tri F F (tri F T W))) :=
  @Tristar3.RG.Six.merge_yx_zy Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eFTB eBFT (Tristar3.PreludeLines.meet_of sym trans) nest W

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT

theorem RG.Six.tie_SF_z_x (W : Word) :
    K (tri B B (tri B B (tri B B W))) (tri T T (tri T T (tri T T W))) :=
  @Tristar3.tie_SF_z_x Word tri T F B K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b B d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFTB) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTFB) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFBT) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) F F _ _) W

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri F B T K pushM pullM sym nest tsen trans eFTB

theorem RG.Six.tie_B_yxxx (w : Word) :
    K (tri (tri w F T) T T) (tri (tri w T T) T B) :=
  @Tristar3.tie_B_zxxx Word tri T B F K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => nest a b T d e) (fun a b d e => nest a b B d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFTB) ((Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) T T _ _) w

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBFT eTBF

theorem RG.Six.merge_xz_zy (W : Word) :
    K (tri T T (tri B B (tri B F W))) (tri B B (tri F F (tri F T W))) :=
  @Tristar3.RG.Six.merge_xz_zy Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBFT eTBF (Tristar3.PreludeLines.meet_of sym trans) nest W

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB

theorem RG.Six.theta_YP_XT (U : Word) (W : Word) :
    K (tri F F (tri F T (tri T T (tri T T (tri T U W))))) (tri T T (tri T T (tri T T (tri F F (tri F U W))))) :=
  @Tristar3.RG.Six.theta_YP_XT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB (Tristar3.PreludeLines.meet_of sym trans) nest U W

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB

theorem RG.Six.lv5F_yx (w : Word) :
    K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) w)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri B B (tri B B B)) w)) :=
  @Tristar3.RG.Six.lv5F_yx Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB (Tristar3.PreludeLines.meet_of sym trans) nest w

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB

theorem RG.Six.square_central_y (P : Word) (W : Word) :
    K (tri T T (tri T T (tri T T (tri F P W)))) (tri F T (tri T T (tri T T (tri T P W)))) :=
  @Tristar3.RG.Six.square_central_y Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB (Tristar3.PreludeLines.meet_of sym trans) nest P W

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri F B T K pushM pullM sym nest tsen trans eTFB

theorem RG.Six.hub6_yyyzzz (W : Word) :
    K (tri F F (tri F B (tri B B W))) (tri T T (tri T F (tri F F W))) :=
  @Tristar3.RG.Six.hub6_yyyzzz Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eTFB (Tristar3.PreludeLines.meet_of sym trans) nest W

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF

theorem RG.Six.tie_SF_y_x (W : Word) :
    K (tri F F (tri F F (tri F F W))) (tri T T (tri T T (tri T T W))) :=
  @Tristar3.tie_SF_z_x Word tri T B F K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b F d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBTF) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTBF) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBFT) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) B B _ _) W

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eTBF

theorem RG.Six.hub6_xxzzzy (W : Word) :
    K (tri T T (tri B B (tri B F W))) (tri F F (tri F T (tri T T W))) :=
  @Tristar3.RG.Six.hub6_xxzzzy Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eFTB eTBF (Tristar3.PreludeLines.meet_of sym trans) nest W

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB

theorem RG.Six.colour_F_yx (w : Word) :
    K (tri (tri F F F) (tri T T T) (tri (tri T T T) (tri T T T) w)) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri B B B) w)) :=
  @Tristar3.RG.Six.colour_F_yx Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB (Tristar3.PreludeLines.meet_of sym trans) nest w

end

end Restated
end Tristar3
