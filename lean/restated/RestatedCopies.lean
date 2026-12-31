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
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT eFBT

theorem Reproof.Copies.copy7_B :
    K (tri B B (tri B B (tri B B B))) (tri B (tri T T (tri T T T)) T) :=
  have eTBF := Frame.pair_5 pushM pullM sym nest tsen trans eBTF eFTB eFBT
  have eTFB := Frame.pair_5 pushM pullM sym nest tsen trans eFTB eBTF eBFT
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c)
include tri T K pushM pullM sym nest tsen trans

theorem Reproof.Copies.copy7_T :
    K (tri T T (tri T T (tri T T T))) (tri T (tri T T (tri T T T)) T) :=
    Place.p058 pushM pullM sym nest tsen trans

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT eFBT

theorem Reproof.Copies.copy7_F :
    K (tri F F (tri F F (tri F F F))) (tri F (tri T T (tri T T T)) T) :=
  have eTFB := Frame.pair_5 pushM pullM sym nest tsen trans eFTB eBTF eBFT
  have eTBF := Frame.pair_5 pushM pullM sym nest tsen trans eBTF eFTB eFBT
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))

end

end Restated
end Tristar3
