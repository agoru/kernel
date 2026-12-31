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
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem ThmEN2.t0540 :
    K (tri T T (tri T T (tri T T (tri T T F)))) (tri T T (tri F F (tri F F (tri F F F)))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eFTB eBTF eFBT T) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (tsen _ _ _ _ _))))))

theorem ThmEN2.t0401 (w1 : Word) (w2 : Word) (w3 : Word) (w4 : Word) :
    K (tri (tri (tri T w1 w2) w3 w4) T T) (tri T w1 (tri w2 (tri w3 w4 T) T)) :=
    sym _ _ (Place.p387 pushM pullM sym nest tsen trans)

end

end Restated
end Tristar3
