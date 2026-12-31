module

prelude
public import Core
public import Parts
public import Q6Braid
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
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Layout.edge_b_a0 (a : Word) (w : Word) :
    K (tri T T (tri T F (tri F F (tri T T (tri T a w))))) (tri F F (tri F T (tri T T (tri F F (tri F a w))))) :=
  @Tristar3.braid_zx Word tri F B T K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b T d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBFT) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFTB) a w

theorem Layout.braid_cubes (a : Word) (w : Word) :
    K (tri F F (tri F T (tri T T (tri F F (tri F a w))))) (tri T T (tri T F (tri F F (tri T T (tri T a w))))) :=
  @Tristar3.braid_zx Word tri T B F K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b F d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBTF) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTFB) a w

theorem Layout.edge_b_a2 (a : Word) (w : Word) :
    K (tri T T (tri T T (tri T F (tri F F (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T a w))))))))))) (tri T T (tri F F (tri F T (tri T T (tri T T (tri T T (tri T T (tri F F (tri F T (tri T T (tri T a w))))))))))) :=
    Place.p044 pushM pullM sym nest tsen trans (Root.B3F3B9_F3B9F3 pushM pullM sym nest tsen trans eTFB eFTB eBTF)

theorem Layout.edge_b_a4 (a : Word) (w : Word) :
    K (tri T T (tri T T (tri T T (tri T F (tri F F (tri T T (tri T T (tri T T (tri T T (tri T T (tri T a w))))))))))) (tri T T (tri T T (tri F F (tri F T (tri T T (tri T T (tri T T (tri T T (tri F F (tri F T (tri T a w))))))))))) :=
    Place.p105 pushM pullM sym nest tsen trans (Root.B3F3B9_F3B9F3 pushM pullM sym nest tsen trans eTFB eFTB eBTF)

theorem Layout.turn_a4_a0 (a : Word) (w : Word) :
    K (tri T T (tri T T (tri T T (tri F F (tri F T (tri T a w)))))) (tri F F (tri F T (tri T T (tri T T (tri T T (tri T a w)))))) :=
    Place.p001 pushM pullM sym nest tsen trans (Root.B6F3_F3B6 pushM pullM sym nest tsen trans eFTB eBTF)

end

end Restated
end Tristar3
