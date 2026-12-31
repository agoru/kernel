module

prelude
public import Exchanges
public import Frame
public import Parts
public import Q6Tower
public import Star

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

theorem Star.star2_TBF (w : Word) :
    K (tri (tri T T T) (tri (tri B B B) (tri B B B) (tri B B B)) w) (tri (tri (tri B B B) (tri B B B) (tri B B B)) (tri F F F) w) :=
  sym _ _ (@Tristar3.act1_y_x Word tri (tri F F F) (tri B B B) (tri T T T) K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun a b d e => nest a b (tri B B B) d e) (fun a b d e => tsen a b (tri B B B) d e) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eTBF eFBT) w)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri F B T K pushM pullM sym nest tsen trans eTFB

theorem Star.star_TFB (w : Word) :
    K (tri T (tri F F F) w) (tri (tri F F F) B w) :=
  @Tristar3.Star.star_TFB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eTFB (Tristar3.PreludeLines.meet_of sym trans) nest w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) {X : Word} {Y : Word} {Z : Word} (h : K (tri Y X (tri X X X)) (tri X X (tri X Z X)))
include tri K pushM pullM sym nest tsen trans X Y Z h

theorem Star.star_frame (w : Word) :
    K (tri Y (tri X X X) w) (tri (tri X X X) Z w) :=
  @Tristar3.Star.star_frame Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest X Y Z h w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Star.star2_BFT (w : Word) :
    K (tri (tri B B B) (tri (tri F F F) (tri F F F) (tri F F F)) w) (tri (tri (tri F F F) (tri F F F) (tri F F F)) (tri T T T) w) :=
  sym _ _ (@Tristar3.act1_y_x Word tri (tri T T T) (tri F F F) (tri B B B) K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun a b d e => nest a b (tri F F F) d e) (fun a b d e => tsen a b (tri F F F) d e) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eBFT eTFB) w)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
include tri F B T K pushM pullM sym nest tsen trans eBTF

theorem Star.star_BTF (w : Word) :
    K (tri B (tri T T T) w) (tri (tri T T T) F w) :=
  @Tristar3.Star.star_BTF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF (Tristar3.PreludeLines.meet_of sym trans) nest w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFBT

theorem Star.star_FBT (w : Word) :
    K (tri F (tri B B B) w) (tri (tri B B B) T w) :=
  @Tristar3.Star.star_FBT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Star.star2_FBT (w : Word) :
    K (tri (tri F F F) (tri (tri B B B) (tri B B B) (tri B B B)) w) (tri (tri (tri B B B) (tri B B B) (tri B B B)) (tri T T T) w) :=
  sym _ _ (@Tristar3.act1_y_x Word tri (tri T T T) (tri B B B) (tri F F F) K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun a b d e => nest a b (tri B B B) d e) (fun a b d e => tsen a b (tri B B B) d e) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eFBT eTBF) w)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eTBF

theorem Star.star_TBF (w : Word) :
    K (tri T (tri B B B) w) (tri (tri B B B) F w) :=
  @Tristar3.Star.star_TBF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eTBF (Tristar3.PreludeLines.meet_of sym trans) nest w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri F B T K pushM pullM sym nest tsen trans eFTB

theorem Star.star_FTB (w : Word) :
    K (tri F (tri T T T) w) (tri (tri T T T) B w) :=
  @Tristar3.Star.star_FTB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eFTB (Tristar3.PreludeLines.meet_of sym trans) nest w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Star.star2_TFB (w : Word) :
    K (tri (tri T T T) (tri (tri F F F) (tri F F F) (tri F F F)) w) (tri (tri (tri F F F) (tri F F F) (tri F F F)) (tri B B B) w) :=
  sym _ _ (@Tristar3.act1_y_x Word tri (tri B B B) (tri F F F) (tri T T T) K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun a b d e => nest a b (tri F F F) d e) (fun a b d e => tsen a b (tri F F F) d e) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eTFB eBFT) w)

theorem Star.star2_FTB (w : Word) :
    K (tri (tri F F F) (tri (tri T T T) (tri T T T) (tri T T T)) w) (tri (tri (tri T T T) (tri T T T) (tri T T T)) (tri B B B) w) :=
  sym _ _ (@Tristar3.act1_y_x Word tri (tri B B B) (tri T T T) (tri F F F) K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun a b d e => nest a b (tri T T T) d e) (fun a b d e => tsen a b (tri T T T) d e) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eFTB eBTF) w)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
include tri F B T K pushM pullM sym nest tsen trans eBFT

theorem Star.star_BFT (w : Word) :
    K (tri B (tri F F F) w) (tri (tri F F F) T w) :=
  @Tristar3.Star.star_BFT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBFT (Tristar3.PreludeLines.meet_of sym trans) nest w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Star.star2_BTF (w : Word) :
    K (tri (tri B B B) (tri (tri T T T) (tri T T T) (tri T T T)) w) (tri (tri (tri T T T) (tri T T T) (tri T T T)) (tri F F F) w) :=
  sym _ _ (@Tristar3.act1_y_x Word tri (tri F F F) (tri T T T) (tri B B B) K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun a b d e => nest a b (tri T T T) d e) (fun a b d e => tsen a b (tri T T T) d e) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eBTF eFTB) w)

end

end Restated
end Tristar3
