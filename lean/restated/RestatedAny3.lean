module

prelude
public import Any3
public import Exchanges
public import Frame
public import Parts

/-! Theorems over the twelve lines of the prelude. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000

namespace Tristar3
namespace Restated

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eTBF eTFB

theorem RG.Any3.of_BFT_TBF_TFB_BTF :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K B T F pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eTBF eTFB (Tristar3.Frame.pair_5 pushM pullM sym nest tsen trans eTFB eBFT (Tristar3.Frame.pair_4 pushM pullM sym nest tsen trans eBFT eTFB eTBF))

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eTBF

theorem RG.Any3.of_BFT_BTF_TBF_TFB :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_TFB Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBFT eBTF eTBF

theorem RG.Any3.of_BFT_BTF_TBF_FBT :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBFT eBTF eTBF

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eFBT eFTB eTFB

theorem RG.Any3.of_FBT_FTB_TFB_BFT :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.RG.Any3.of_FBT_FTB_TFB_BFT Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFBT eFTB eTFB

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri K F B T pushM pullM sym nest tsen trans eFBT eFTB eTBF

theorem RG.Any3.of_FBT_FTB_TBF_TFB :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K T F B pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFTB eFBT (Tristar3.Frame.pair_5 pushM pullM sym nest tsen trans eFBT eTBF (Tristar3.Frame.pair_4 pushM pullM sym nest tsen trans eTBF eFBT eFTB))

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eBTF eFTB eTFB

theorem RG.Any3.of_BTF_FTB_TFB_FBT :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eFTB eBTF eTFB) eBTF (Tristar3.Frame.pair_1 pushM pullM sym nest tsen trans eFTB eBTF eTFB)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eFBT

theorem RG.Any3.of_BFT_BTF_FBT_FTB :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K F T B pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest (Tristar3.Frame.mixed_1 pushM pullM sym nest tsen trans eBFT eBTF eFBT) (Tristar3.Frame.mixed_3 pushM pullM sym nest tsen trans eBFT eBTF eFBT) eBTF

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eFTB eTFB

theorem RG.Any3.of_BFT_FTB_TFB_TBF :
    K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K T B F pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eTFB eBFT eFTB) eBFT (Tristar3.Frame.pair_1 pushM pullM sym nest tsen trans eTFB eBFT eFTB)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eFBT eFTB

theorem RG.Any3.of_BFT_FBT_FTB_TBF :
    K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  @Tristar3.RG.Any3.of_BFT_FBT_FTB_TBF Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBFT eFBT eFTB

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri K F B T pushM pullM sym nest tsen trans eBTF eFBT eFTB

theorem RG.Any3.of_BTF_FBT_FTB_TFB :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K T F B pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFTB eFBT (Tristar3.Frame.pair_4 pushM pullM sym nest tsen trans eBTF eFTB eFBT)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eFTB

theorem RG.Any3.of_BFT_BTF_FTB_TFB :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_FTB_TFB Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBFT eBTF eFTB

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eBTF eFTB eTFB

theorem RG.Any3.of_BTF_FTB_TFB_TBF :
    K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K T B F pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBTF (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eFTB eBTF eTFB) (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eBTF eFTB (Tristar3.Frame.pair_1 pushM pullM sym nest tsen trans eFTB eBTF eTFB))

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eTBF eTFB

theorem RG.Any3.of_BFT_TBF_TFB_FTB :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K F T B pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eTFB eTBF (Tristar3.Frame.pair_4 pushM pullM sym nest tsen trans eBFT eTFB eTBF)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eFTB eTBF eTFB

theorem RG.Any3.of_FTB_TBF_TFB_BTF :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.RG.Any3.of_FTB_TBF_TFB_BTF Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFTB eTBF eTFB

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eFBT eTBF

theorem RG.Any3.of_BFT_FBT_TBF_TFB :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K T F B pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eTBF eFBT (Tristar3.Frame.pair_1 pushM pullM sym nest tsen trans eFBT eTBF eBFT)) eFBT eBFT

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eFTB eTFB

theorem RG.Any3.of_BFT_FTB_TFB_FBT :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBFT (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eTFB eBFT eFTB) (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eBFT eTFB (Tristar3.Frame.pair_1 pushM pullM sym nest tsen trans eTFB eBFT eFTB))

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eFBT eFTB eTFB

theorem RG.Any3.of_FBT_FTB_TFB_TBF :
    K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  @Tristar3.RG.Any3.of_FBT_FTB_TFB_TBF Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFBT eFTB eTFB

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eFBT eTFB

theorem RG.Any3.of_BFT_FBT_TFB_BTF :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K B T F pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eBFT eTFB eFBT) eTFB (Tristar3.Frame.pair_1 pushM pullM sym nest tsen trans eBFT eTFB eFBT)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eFBT eTBF eTFB

theorem RG.Any3.of_FBT_TBF_TFB_FTB :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.RG.Any3.of_FBT_TBF_TFB_FTB Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFBT eTBF eTFB

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri K F B T pushM pullM sym nest tsen trans eBTF eFTB eTBF

theorem RG.Any3.of_BTF_FTB_TBF_BFT :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K B F T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eBTF eFTB eTBF) eFTB (Tristar3.Frame.pair_1 pushM pullM sym nest tsen trans eBTF eFTB eTBF)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eFBT eFTB eTFB

theorem RG.Any3.of_FBT_FTB_TFB_BTF :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.RG.Any3.of_FBT_FTB_TFB_BTF Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFBT eFTB eTFB

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eFTB

theorem RG.Any3.of_BFT_BTF_FTB_FBT :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_FTB_FBT Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBFT eBTF eFTB

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri K F B T pushM pullM sym nest tsen trans eBTF eFBT eTBF

theorem RG.Any3.of_BTF_FBT_TBF_TFB :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K T F B pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eTBF eFBT eBTF) eFBT (Tristar3.Frame.pair_1 pushM pullM sym nest tsen trans eTBF eFBT eBTF)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eFBT

theorem RG.Any3.of_BFT_BTF_FBT_TFB :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K T F B pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest (Tristar3.Frame.mixed_2 pushM pullM sym nest tsen trans eBFT eBTF eFBT) eFBT eBFT

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eBTF eTBF eTFB

theorem RG.Any3.of_BTF_TBF_TFB_BFT :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K B F T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest (Tristar3.Frame.mixed_1 pushM pullM sym nest tsen trans eTBF eTFB eBTF) (Tristar3.Frame.mixed_2 pushM pullM sym nest tsen trans (Tristar3.Frame.mixed_2 pushM pullM sym nest tsen trans eTBF eTFB eBTF) eBTF (Tristar3.Frame.mixed_1 pushM pullM sym nest tsen trans eTBF eTFB eBTF)) eTFB

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eFTB

theorem RG.Any3.of_BFT_BTF_FTB_TBF :
    K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_FTB_TBF Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBFT eBTF eFTB

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eFBT eTBF eTFB

theorem RG.Any3.of_FBT_TBF_TFB_BFT :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.RG.Any3.of_FBT_TBF_TFB_BFT Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFBT eTBF eTFB

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eTFB

theorem RG.Any3.of_BFT_BTF_TFB_FBT :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBFT eBTF (Tristar3.Frame.pair_4 pushM pullM sym nest tsen trans eTFB eBFT eBTF)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eFBT eTBF

theorem RG.Any3.of_BFT_FBT_TBF_BTF :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K B T F pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eTBF (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eFBT eTBF eBFT) (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eTBF eFBT (Tristar3.Frame.pair_1 pushM pullM sym nest tsen trans eFBT eTBF eBFT))

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri K F B T pushM pullM sym nest tsen trans eBTF eFBT eTBF

theorem RG.Any3.of_BTF_FBT_TBF_FTB :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K F T B pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eFBT eTBF (Tristar3.Frame.pair_1 pushM pullM sym nest tsen trans eTBF eFBT eBTF)) eTBF eBTF

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eTBF eTFB

theorem RG.Any3.of_BFT_TBF_TFB_FBT :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBFT (Tristar3.Frame.pair_4 pushM pullM sym nest tsen trans eBFT eTFB eTBF) eTBF

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eTFB

theorem RG.Any3.of_BFT_BTF_TFB_FTB :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K F T B pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eTFB (Tristar3.Frame.pair_4 pushM pullM sym nest tsen trans eTFB eBFT eBTF) eBTF

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eFTB eTFB

theorem RG.Any3.of_BFT_FTB_TFB_BTF :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K B T F pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eBFT eTFB (Tristar3.Frame.pair_1 pushM pullM sym nest tsen trans eTFB eBFT eFTB)) eTFB eFTB

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eBTF eTBF eTFB

theorem RG.Any3.of_BTF_TBF_TFB_FBT :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest (Tristar3.Frame.mixed_2 pushM pullM sym nest tsen trans eTBF eTFB eBTF) eBTF eTBF

theorem RG.Any3.of_BTF_TBF_TFB_FTB :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K F T B pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eTFB eTBF eBTF

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eFBT eTBF

theorem RG.Any3.of_BFT_FBT_TBF_FTB :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K F T B pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eFBT eTBF eBFT) eTBF (Tristar3.Frame.pair_1 pushM pullM sym nest tsen trans eFBT eTBF eBFT)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri K F B T pushM pullM sym nest tsen trans eBTF eFTB eTBF

theorem RG.Any3.of_BTF_FTB_TBF_FBT :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eFTB eBTF (Tristar3.Frame.pair_1 pushM pullM sym nest tsen trans eBTF eFTB eTBF)) eBTF eTBF

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri K F B T pushM pullM sym nest tsen trans eFBT eFTB eTBF

theorem RG.Any3.of_FBT_FTB_TBF_BTF :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K B T F pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eTBF (Tristar3.Frame.pair_4 pushM pullM sym nest tsen trans eTBF eFBT eFTB) eFTB

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eFBT eTFB

theorem RG.Any3.of_BFT_FBT_TFB_TBF :
    K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K T B F pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eTFB eBFT (Tristar3.Frame.pair_1 pushM pullM sym nest tsen trans eBFT eTFB eFBT)) eBFT eFBT

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eFBT eTBF eTFB

theorem RG.Any3.of_FBT_TBF_TFB_BTF :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.RG.Any3.of_FBT_TBF_TFB_BTF Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFBT eTBF eTFB

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri K F B T pushM pullM sym nest tsen trans eBTF eFTB eTBF

theorem RG.Any3.of_BTF_FTB_TBF_TFB :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  @Tristar3.RG.Any3.of_BTF_FTB_TBF_TFB Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBTF eFTB eTBF

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eFTB eTBF eTFB

theorem RG.Any3.of_FTB_TBF_TFB_BFT :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.RG.Any3.of_FTB_TBF_TFB_BFT Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFTB eTBF eTFB

theorem RG.Any3.of_FTB_TBF_TFB_FBT :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest (Tristar3.Frame.mixed_1 pushM pullM sym nest tsen trans eTFB eTBF eFTB) (Tristar3.Frame.mixed_2 pushM pullM sym nest tsen trans (Tristar3.Frame.mixed_2 pushM pullM sym nest tsen trans eTFB eTBF eFTB) eFTB (Tristar3.Frame.mixed_1 pushM pullM sym nest tsen trans eTFB eTBF eFTB)) eTBF

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eBTF eFTB eTFB

theorem RG.Any3.of_BTF_FTB_TFB_BFT :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K B F T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eBTF eFTB (Tristar3.Frame.pair_1 pushM pullM sym nest tsen trans eFTB eBTF eTFB)) eFTB eTFB

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eFBT eFTB

theorem RG.Any3.of_BFT_FBT_FTB_BTF :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.RG.Any3.of_BFT_FBT_FTB_BTF Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBFT eFBT eFTB

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri K F B T pushM pullM sym nest tsen trans eBTF eFBT eFTB

theorem RG.Any3.of_BTF_FBT_FTB_TBF :
    K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K T B F pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBTF (Tristar3.Frame.pair_4 pushM pullM sym nest tsen trans eBTF eFTB eFBT) eFBT

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eTFB

theorem RG.Any3.of_BFT_BTF_TFB_TBF :
    K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K T B F pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBTF eBFT (Tristar3.Frame.pair_5 pushM pullM sym nest tsen trans eBFT eTFB (Tristar3.Frame.pair_4 pushM pullM sym nest tsen trans eTFB eBFT eBTF))

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri K F B T pushM pullM sym nest tsen trans eBTF eFBT eTBF

theorem RG.Any3.of_BTF_FBT_TBF_BFT :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K B F T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFBT (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eTBF eFBT eBTF) (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eFBT eTBF (Tristar3.Frame.pair_1 pushM pullM sym nest tsen trans eTBF eFBT eBTF))

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri K F B T pushM pullM sym nest tsen trans eBTF eFBT eFTB

theorem RG.Any3.of_BTF_FBT_FTB_BFT :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K B F T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFBT eFTB (Tristar3.Frame.pair_5 pushM pullM sym nest tsen trans eFTB eBTF (Tristar3.Frame.pair_4 pushM pullM sym nest tsen trans eBTF eFTB eFBT))

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eFBT eTFB

theorem RG.Any3.of_BFT_FBT_TFB_FTB :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K F T B pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eTFB (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eBFT eTFB eFBT) (Tristar3.Frame.pair_2 pushM pullM sym nest tsen trans eTFB eBFT (Tristar3.Frame.pair_1 pushM pullM sym nest tsen trans eBFT eTFB eFBT))

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eFBT

theorem RG.Any3.of_BFT_BTF_FBT_TBF :
    K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K T B F pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBTF eBFT eFBT

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri K F B T pushM pullM sym nest tsen trans eFBT eFTB eTBF

theorem RG.Any3.of_FBT_FTB_TBF_BFT :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K B F T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFBT eFTB (Tristar3.Frame.pair_4 pushM pullM sym nest tsen trans eTBF eFBT eFTB)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eFBT eFTB

theorem RG.Any3.of_BFT_FBT_FTB_TFB :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  @Tristar3.RG.Any3.of_BFT_FBT_FTB_TFB Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBFT eFBT eFTB

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eTBF

theorem RG.Any3.of_BFT_BTF_TBF_FTB :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.RG.Any3.of_BFT_BTF_TBF_FTB Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBFT eBTF eTBF

end

end Restated
end Tristar3
