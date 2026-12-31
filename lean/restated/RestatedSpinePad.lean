module

prelude
public import Exchanges
public import Parts
public import SpinePad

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

theorem Spine.Pad.glue_of (a : Word) (b : Word) (c : Word) (d : Word) (e : Word) :
    K (tri (tri a b c) d e) (tri a b (tri c d e)) :=
  @Tristar3.Spine.Pad.glue_of Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest a b c d e

theorem Spine.Pad.n23_base (a : Word) (b : Word) (c : Word) (d : Word) (e : Word) :
    K (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  @Tristar3.Spine.Pad.n23_base Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest a b c d e

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (trans : ∀ (a b c : Word), K a b → K b c → K a c)
include tri K pushM pullM sym nest trans

theorem Spine.Pad.refl (u : Word) :
    K u u :=
  @Tristar3.Spine.Pad.refl Word tri K (Tristar3.PreludeLines.meet_of sym trans) nest (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) u

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c)
include tri K pushM pullM sym nest tsen trans

theorem Spine.Pad.glue_of_base (a : Word) (b : Word) (c : Word) (d : Word) (e : Word) :
    K (tri (tri a b c) d e) (tri a b (tri c d e)) :=
  @Tristar3.Spine.Pad.glue_of_base Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest a b c d e

theorem Spine.Pad.n23 (a : Word) (b : Word) (c : Word) (d : Word) (e : Word) :
    K (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  @Tristar3.Spine.Pad.n23 Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest a b c d e

end

end Restated
end Tristar3
