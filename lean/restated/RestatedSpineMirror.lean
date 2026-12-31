module

prelude
public import Exchanges
public import Parts
public import SpineMirror

/-! Theorems over the twelve lines of the prelude. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000

namespace Tristar3
namespace Restated

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri K F B T pushM pullM sym nest tsen trans eBTF eFTB

theorem Spine.Mirror.carry_FTB (W : Word) :
    K (tri T T (tri T (tri F T B) W)) (tri (tri B T F) T (tri T T W)) :=
  @Tristar3.Spine.Mirror.carry_FTB Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBTF eFTB W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri K F B T pushM pullM sym nest tsen trans eFTB

theorem Spine.Mirror.carry_B (W : Word) :
    K (tri T T (tri T B W)) (tri F T (tri T T W)) :=
  @Tristar3.Spine.Mirror.carry_B Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFTB W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri K F B T pushM pullM sym nest tsen trans eBTF eFTB

theorem Spine.Mirror.carry_FTB7 (W : Word) :
    K (tri T T (tri T (tri (tri F T B) T (tri F T B)) W)) (tri (tri (tri B T F) T (tri B T F)) T (tri T T W)) :=
  @Tristar3.Spine.Mirror.carry_FTB7 Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBTF eFTB W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
include tri K F B T pushM pullM sym nest tsen trans eBTF

theorem Spine.Mirror.carry_F (W : Word) :
    K (tri T T (tri T F W)) (tri B T (tri T T W)) :=
  @Tristar3.Spine.Mirror.carry_F Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBTF W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (trans : ∀ (a b c : Word), K a b → K b c → K a c)
include tri K T pushM pullM sym nest trans

theorem Spine.Mirror.carry_T (W : Word) :
    K (tri T T (tri T T W)) (tri T T (tri T T W)) :=
  @Tristar3.Spine.Mirror.carry_T Word tri K T (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.meet_of sym trans) nest W

end

end Restated
end Tristar3
