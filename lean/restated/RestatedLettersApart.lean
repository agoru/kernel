module

prelude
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
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (trans : ∀ (a b c : Word), K a b → K b c → K a c)
include tri K pushM pullM sym nest trans

theorem LettersApart.row_self (q : Word) (w : Word) :
    K (tri q q (tri q q w)) (tri q q (tri q q w)) :=
  Place.same pullM sym nest trans _

end

end Restated
end Tristar3
