module

prelude
public import Closing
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
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c)
include tri K pushM pullM sym nest tsen trans

theorem PreludeClosing.cube_close2 (l : Word) (u : Word) :
    K (tri (tri l l l) (tri l l l) (tri (tri l l l) (tri l l l) u)) (tri l l (tri l l (tri l l (tri l l (tri l l (tri l l u)))))) :=
  @Tristar3.PreludeClosing.cube_close2 Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest l u

theorem PreludeClosing.cube_close3 (l : Word) (u : Word) :
    K (tri (tri l l l) (tri l l l) (tri (tri l l l) (tri l l l) (tri (tri l l l) (tri l l l) u))) (tri l l (tri l l (tri l l (tri l l (tri l l (tri l l (tri l l (tri l l (tri l l u))))))))) :=
  @Tristar3.PreludeClosing.cube_close3 Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest l u

theorem PreludeClosing.cube_close1 (l : Word) (u : Word) :
    K (tri (tri l l l) (tri l l l) u) (tri l l (tri l l (tri l l u))) :=
  @Tristar3.PreludeClosing.cube_close1 Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest l u

end

end Restated
end Tristar3
