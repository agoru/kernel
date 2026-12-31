module

prelude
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
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eTFB eTBF eFBT

theorem PreludeLines.eFTB :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.PreludeLines.eFTB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eTFB eTBF eFBT sym trans nest

theorem PreludeLines.eBFT :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.PreludeLines.eBFT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eTFB eTBF eFBT sym trans nest

theorem PreludeLines.eBTF :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.PreludeLines.eBTF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eTFB eTBF eFBT sym trans nest

end

end Restated
end Tristar3
