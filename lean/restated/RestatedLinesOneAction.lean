module

prelude
public import Core
public import Exchanges
public import Frame
public import HostBonds
public import Parts
public import Q6Hub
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
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF

theorem Lines.One.inverse_before_yx (w : Word) :
    K (tri T T (tri T T (tri T F (tri F F (tri F F (tri F T w)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  have eTFB := Frame.mixed_2 pushM pullM sym nest tsen trans eBTF eBFT eTBF
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _))))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF eFBT

theorem Lines.One.inverse_before_yyz (w : Word) :
    K (tri B B (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_F5T12F pushM pullM sym nest tsen trans eBTF (Frame.pair_1 pushM pullM sym nest tsen trans eTBF eFBT eBTF) eFTB eFBT _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF

theorem Lines.One.inverse_before_yxy (w : Word) :
    K (tri F F (tri F F (tri F T (tri T T (tri T T (tri F F (tri F F (tri F F (tri T F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_F5B5F6BF pushM pullM sym nest tsen trans eFTB (Frame.pair_1 pushM pullM sym nest tsen trans eTFB eBFT eFTB) eBTF _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT

theorem Lines.One.inverse_after_zzz (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have eTBF := Frame.mixed_2 pushM pullM sym nest tsen trans eFTB eFBT eTFB
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _) (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _)))))))) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (tsen _ _ _ _ _))))))))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eFBT

theorem Lines.One.inverse_before_xxz (w : Word) :
    K (tri B B (tri B B (tri B T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_F5B12F pushM pullM sym nest tsen trans eBTF (Frame.pair_2 pushM pullM sym nest tsen trans eFTB eBTF eTFB) eFTB _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT

theorem Lines.One.inverse_before_zzx (w : Word) :
    K (tri T T (tri T T (tri T B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have eTBF := Frame.mixed_2 pushM pullM sym nest tsen trans eFTB eFBT eTFB
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _)) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _) (nest _ _ _ _ _))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _
  _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))))))))))))))))))))))))

theorem Lines.One.inverse_after_zzx (w : Word) :
    K (tri B B (tri T T (tri T T (tri T T (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_F2B6F10 pushM pullM sym nest tsen trans (Frame.mixed_1 pushM pullM sym nest tsen trans eFTB eFBT eTFB) (Frame.mixed_3 pushM pullM sym nest tsen trans eFTB eFBT eTFB) eFTB _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF

theorem Lines.One.inverse_after_xyy (w : Word) :
    K (tri T F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have eTFB := Frame.mixed_2 pushM pullM sym nest tsen trans eBTF eBFT eTBF
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _)) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _) (nest _ _ _ _ _))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _
  _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))))))))))))))))))))))

theorem Lines.One.inverse_before_yyy (w : Word) :
    K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  @Tristar3.HostBonds.refl_F Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eBFT (Tristar3.Frame.mixed_3 pushM pullM sym nest tsen trans eBTF eBFT eTBF) (Tristar3.PreludeLines.meet_of sym trans) nest w

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF eFBT

theorem Lines.One.inverse_before_zxz (w : Word) :
    K (tri B B (tri B B (tri B T (tri T T (tri T T (tri B B (tri B B (tri B B (tri T B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_F5B5F6BF pushM pullM sym nest tsen trans eBTF (Frame.pair_1 pushM pullM sym nest tsen trans eTBF eFBT eBTF) eFTB _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT

theorem Lines.One.inverse_before_xzz (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri T T (tri T T (tri T T (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_F10B6F2 pushM pullM sym nest tsen trans (Frame.mixed_1 pushM pullM sym nest tsen trans eFTB eFBT eTFB) (Frame.mixed_3 pushM pullM sym nest tsen trans eFTB eFBT eTFB) eFTB _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eFBT

theorem Lines.One.inverse_before_xz (w : Word) :
    K (tri B B (tri B B (tri B T (tri T T (tri T T (tri T B w)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
    sym _ _ (Root.B12_F5B6F pushM pullM sym nest tsen trans eBTF (Frame.pair_2 pushM pullM sym nest tsen trans eFTB eBTF eTFB) eFTB _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Lines.One.inverse_before_xyz (w : Word) :
    K (tri B B (tri B B (tri B F (tri F F (tri F F (tri T T (tri T T (tri T T (tri F B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_F5T5B6TF pushM pullM sym nest tsen trans eBTF eBFT eFTB eFBT _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT

theorem Lines.One.inverse_before_zz (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.p2_zzzzzzzzzzzz Word tri T F B K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b B d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFTB) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTFB) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFBT) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) F F _ _) w

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF

theorem Lines.One.inverse_before_yxx (w : Word) :
    K (tri T T (tri T T (tri T T (tri T T (tri T T (tri F F (tri F F (tri F F (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have eTFB := Frame.mixed_2 pushM pullM sym nest tsen trans eBTF eBFT eTBF
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (tsen _ _ _ _ _))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF

theorem Lines.One.inverse_after_yzy (w : Word) :
    K (tri F B (tri F F (tri F F (tri F F (tri B B (tri B B (tri B F (tri F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_FTF6T5F5 pushM pullM sym nest tsen trans eTBF (Frame.pair_5 pushM pullM sym nest tsen trans eTFB eBFT eBTF) (Frame.pair_5 pushM pullM sym nest tsen trans eBFT eTFB eTBF) eBTF eBFT _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT

theorem Lines.One.inverse_after_behind_xz (w : Word) :
    K (tri (tri (tri (tri (tri (tri w T B) B B) B B) B T) T T) T T) (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) :=
  have eTBF := Frame.mixed_2 pushM pullM sym nest tsen trans eFTB eFBT eTFB
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  Core.pushB pushM pullM sym nest tsen trans _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (gl _ _ _ _ _)) (gl _ _ _ _ _))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (gl _ _ _ _ _))))))))) _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (gl _ _ _ _ _))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF

theorem Lines.One.inverse_after_yyx (w : Word) :
    K (tri F F (tri T T (tri T T (tri T T (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_F2B6F10 pushM pullM sym nest tsen trans (Frame.mixed_1 pushM pullM sym nest tsen trans eBTF eBFT eTBF) (Frame.mixed_3 pushM pullM sym nest tsen trans eBTF eBFT eTBF) eBTF _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF

theorem Lines.One.inverse_after_yyz (w : Word) :
    K (tri F F (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_F2T6F10 pushM pullM sym nest tsen trans eTBF (Frame.pair_5 pushM pullM sym nest tsen trans eTFB eBFT eBTF) (Frame.pair_5 pushM pullM sym nest tsen trans eBFT eTFB eTBF) eBTF _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
include tri F B T K pushM pullM sym nest tsen trans eBFT

theorem Lines.One.screw3_yz (p : Word) (w : Word) :
    K (tri F F (tri F F (tri F F (tri T p w)))) (tri F F (tri F B (tri F F (tri F p w)))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFBT

theorem Lines.One.screw3_zy (p : Word) (w : Word) :
    K (tri B B (tri B B (tri B B (tri T p w)))) (tri B B (tri B F (tri B B (tri B p w)))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Lines.One.inverse_after_zxy (w : Word) :
    K (tri B T (tri F F (tri F F (tri F F (tri T T (tri T T (tri T B (tri B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_FBT6B5F5 pushM pullM sym nest tsen trans eTFB eBTF eBFT eFTB eFBT _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF

theorem Lines.One.inverse_after_behind_xy (w : Word) :
    K (tri (tri (tri (tri (tri (tri w T F) F F) F F) F T) T T) T T) (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) :=
  have eTFB := Frame.mixed_2 pushM pullM sym nest tsen trans eBTF eBFT eTBF
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  Core.pushB pushM pullM sym nest tsen trans _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (gl _ _ _ _ _)) (gl _ _ _ _ _))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (gl _ _ _ _ _))))))))) _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (gl _ _ _ _ _))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF

theorem Lines.One.inverse_after_yxy (w : Word) :
    K (tri F T (tri F F (tri F F (tri F F (tri T T (tri T T (tri T F (tri F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_FBF6B5F5 pushM pullM sym nest tsen trans eTFB eTBF eFTB (Frame.pair_1 pushM pullM sym nest tsen trans eTFB eBFT eFTB) eBTF _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eFBT

theorem Lines.One.inverse_after_zx (w : Word) :
    K (tri B T (tri T T (tri T T (tri T B (tri B B (tri B B w)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
    sym _ _ (Root.B12_FB6F5 pushM pullM sym nest tsen trans eBTF (Frame.pair_2 pushM pullM sym nest tsen trans eFTB eBTF eTFB) eFTB _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF

theorem Lines.One.inverse_after_yyy (w : Word) :
    K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  @Tristar3.HostBonds.refl_F Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eBFT (Tristar3.Frame.mixed_3 pushM pullM sym nest tsen trans eBTF eBFT eTBF) (Tristar3.PreludeLines.meet_of sym trans) nest w

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF

theorem Lines.One.inverse_after_yz (w : Word) :
    K (tri F B (tri B B (tri B B (tri B F (tri F F (tri F F w)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
    sym _ _ (Root.B12_FT6F5 pushM pullM sym nest tsen trans eTBF (Frame.pair_5 pushM pullM sym nest tsen trans eTFB eBFT eBTF) (Frame.pair_5 pushM pullM sym nest tsen trans eBFT eTFB eTBF) eBTF _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT

theorem Lines.One.inverse_after_xz (w : Word) :
    K (tri T B (tri B B (tri B B (tri B T (tri T T (tri T T w)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  have eTBF := Frame.mixed_2 pushM pullM sym nest tsen trans eFTB eFBT eTFB
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Lines.One.inverse_after_behind_yy (w : Word) :
    K (tri (tri (tri (tri (tri (tri w F F) F F) F F) F F) F F) F F) (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (gl _ _ _ _ _))))))))) _))))) (nest _ _ _ _ _))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (gl _ _ _ _ _))))))))) _) (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _
  _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (nest _ _ _ _ _)))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF

theorem Lines.One.inverse_after_xyz (w : Word) :
    K (tri T F (tri B B (tri B B (tri B B (tri F F (tri F F (tri F T (tri T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have eFBT := Frame.pair_5 pushM pullM sym nest tsen trans eBFT eTFB eTBF
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (gl _ _ _ _ _))))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ eTBF) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (pf _ _ (nest _ _ _ _ _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans
  (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (gl _ _ _ _ _)))) _) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _))))))))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))) (sym _ _ (tsen _ _ _ _ _))))))) (trans _ _ _ (gl _ _ _ _ _) (trans _
  _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (gl _ _ _ _ _) (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _))))))) (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (pf _ _ (sym _ _ (nest _ _ _ _ _))) (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (nest _ _ _ _ _))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (nest _ _ _ _ _))) (trans _ _ _ (tsen _ _
  _ _ _) (pf _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))))))))))))))))))))))))))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF eFBT

theorem Lines.One.inverse_after_xzy (w : Word) :
    K (tri T B (tri F F (tri F F (tri F F (tri B B (tri B B (tri B T (tri T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have eBFT := Frame.pair_1 pushM pullM sym nest tsen trans eTBF eFBT eBTF
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (gl _ _ _ _ _))))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ eTFB) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (pf _ _ (nest _ _ _ _ _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans
  (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (gl _ _ _ _ _)))) _) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _))))))))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))) (sym _ _ (tsen _ _ _ _ _))))))) (trans _ _ _ (gl _ _ _ _ _) (trans _
  _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (gl _ _ _ _ _) (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _))))))) (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (pf _ _ (sym _ _ (nest _ _ _ _ _))) (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (nest _ _ _ _ _))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (nest _ _ _ _ _))) (trans _ _ _ (tsen _ _
  _ _ _) (pf _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))))))))))))))))))))))))))))))))))

theorem Lines.One.inverse_after_zxz (w : Word) :
    K (tri B T (tri B B (tri B B (tri B B (tri T T (tri T T (tri T B (tri B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_FBF6B5F5 pushM pullM sym nest tsen trans eTBF eTFB eBTF (Frame.pair_1 pushM pullM sym nest tsen trans eTBF eFBT eBTF) eFTB _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF

theorem Lines.One.inverse_before_zy (w : Word) :
    K (tri F F (tri F F (tri F B (tri B B (tri B B (tri B F w)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
    sym _ _ (Root.B12_F5T6F pushM pullM sym nest tsen trans (Frame.pair_5 pushM pullM sym nest tsen trans eTFB eBFT eBTF) (Frame.pair_5 pushM pullM sym nest tsen trans eBFT eTFB eTBF) eBTF eBFT _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT

theorem Lines.One.inverse_before_zx (w : Word) :
    K (tri T T (tri T T (tri T B (tri B B (tri B B (tri B T w)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  have eTBF := Frame.mixed_2 pushM pullM sym nest tsen trans eFTB eFBT eTFB
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _))))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Lines.One.inverse_after_yxz (w : Word) :
    K (tri F T (tri B B (tri B B (tri B B (tri T T (tri T T (tri T F (tri F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_FBT6B5F5 pushM pullM sym nest tsen trans eTBF eFTB eFBT eBTF eBFT _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri F B T K pushM pullM sym nest tsen trans eTFB

theorem Lines.One.screw3_yx (p : Word) (w : Word) :
    K (tri F F (tri F F (tri F F (tri B p w)))) (tri F F (tri F T (tri F F (tri F p w)))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Lines.One.inverse_after_zyx (w : Word) :
    K (tri B F (tri T T (tri T T (tri T T (tri F F (tri F F (tri F B (tri B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_FTB6T5F5 pushM pullM sym nest tsen trans eTFB eBTF eBFT eFTB eFBT _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF

theorem Lines.One.inverse_before_zzy (w : Word) :
    K (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_F5T12F pushM pullM sym nest tsen trans (Frame.pair_5 pushM pullM sym nest tsen trans eTFB eBFT eBTF) (Frame.pair_5 pushM pullM sym nest tsen trans eBFT eTFB eTBF) eBTF eBFT _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF

theorem Lines.One.inverse_after_yy (w : Word) :
    K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.p2_zzzzzzzzzzzz Word tri T B F K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b F d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBTF) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTBF) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBFT) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) B B _ _) w

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Lines.One.inverse_before_xzy (w : Word) :
    K (tri F F (tri F F (tri F B (tri B B (tri B B (tri T T (tri T T (tri T T (tri B F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_F5T5B6TF pushM pullM sym nest tsen trans eFTB eFBT eBTF eBFT _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT

theorem Lines.One.inverse_after_zz (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.p2_zzzzzzzzzzzz Word tri T F B K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b B d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFTB) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTFB) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFBT) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) F F _ _) w

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF

theorem Lines.One.inverse_after_xxy (w : Word) :
    K (tri T T (tri F F (tri F F (tri F F (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have eTFB := Frame.mixed_2 pushM pullM sym nest tsen trans eBTF eBFT eTBF
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (tsen _ _ _ _ _))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT

theorem Lines.One.inverse_after_xxz (w : Word) :
    K (tri T T (tri B B (tri B B (tri B B (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have eTBF := Frame.mixed_2 pushM pullM sym nest tsen trans eFTB eFBT eTFB
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (tsen _ _ _ _ _))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF eFBT

theorem Lines.One.inverse_before_yzz (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_F10T6F2 pushM pullM sym nest tsen trans eBTF (Frame.pair_1 pushM pullM sym nest tsen trans eTBF eFBT eBTF) eFTB eFBT _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT eTBF

theorem Lines.One.inverse_after_behind_zx (w : Word) :
    K (tri (tri (tri (tri (tri (tri w B T) T T) T T) T B) B B) B B) (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) :=
  have eFBT := Frame.pair_2 pushM pullM sym nest tsen trans eBTF eFTB eTBF
  have eTFB := Frame.pair_1 pushM pullM sym nest tsen trans eBTF eFTB eTBF
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ eFTB) (sym _ _ (gl _ _ _ _ _)))) _) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (gl _ _ _ _ _)) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (tsen _ _ _ _ _) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ eBTF) (sym _ _ (gl _ _ _ _ _)))) _))) (sym _ _ (tsen _ _ _ _ _)))))))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ eFTB) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (pushM _ _ _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (gl _ _ _ _ _)))) _) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _))) (trans _ _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (trans
  _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _))))) (sym _ _ (gl _ _ _ _ _)))))))) (nest _ _ _ _ _))))))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (gl _ _ _ _ _))))))))) _) (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (nest _ _ _ _ _)))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF

theorem Lines.One.inverse_before_xyy (w : Word) :
    K (tri F F (tri F F (tri F F (tri F F (tri F F (tri T T (tri T T (tri T T (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_F10B6F2 pushM pullM sym nest tsen trans (Frame.mixed_1 pushM pullM sym nest tsen trans eBTF eBFT eTBF) (Frame.mixed_3 pushM pullM sym nest tsen trans eBTF eBFT eTBF) eBTF _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT eTBF

theorem Lines.One.inverse_before_xxy (w : Word) :
    K (tri F F (tri F F (tri F T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_F5B12F pushM pullM sym nest tsen trans eFTB (Frame.pair_2 pushM pullM sym nest tsen trans eBTF eFTB eTBF) eBTF _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF

theorem Lines.One.inverse_before_yzy (w : Word) :
    K (tri F F (tri F F (tri F B (tri B B (tri B B (tri F F (tri F F (tri F F (tri B F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_F5T5F6TF pushM pullM sym nest tsen trans (Frame.pair_5 pushM pullM sym nest tsen trans eTFB eBFT eBTF) (Frame.pair_5 pushM pullM sym nest tsen trans eBFT eTFB eTBF) eBTF eBFT _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF eFBT

theorem Lines.One.inverse_after_zy (w : Word) :
    K (tri B F (tri F F (tri F F (tri F B (tri B B (tri B B w)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
    sym _ _ (Root.B12_FT6F5 pushM pullM sym nest tsen trans eTFB eBTF (Frame.pair_1 pushM pullM sym nest tsen trans eTBF eFBT eBTF) eFTB _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT

theorem Lines.One.inverse_before_zxx (w : Word) :
    K (tri T T (tri T T (tri T T (tri T T (tri T T (tri B B (tri B B (tri B B (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have eTBF := Frame.mixed_2 pushM pullM sym nest tsen trans eFTB eFBT eTFB
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (tsen _ _ _ _ _))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Lines.One.inverse_after_behind_yz (w : Word) :
    K (tri (tri (tri (tri (tri (tri w F B) B B) B B) B F) F F) F F) (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ eTBF) (sym _ _ (gl _ _ _ _ _)))) _) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (gl _ _ _ _ _)) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (tsen _ _ _ _ _) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ eFBT) (sym _ _ (gl _ _ _ _ _)))) _))) (sym _ _ (tsen _ _ _ _ _)))))))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ eTBF) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (pushM _ _ _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (gl _ _ _ _ _)))) _) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _))) (trans _ _ _ (pf _ _ (nest _ _ _ _ _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (pushM _ _ _ _ (tsen _ _ _ _ _)) (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _
  _ (gl _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (gl _ _ _ _ _)))) _) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _))))))))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))) (sym _ _ (tsen _ _ _ _ _))))))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (Core.every pushM
  pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _))))) (sym _ _ (gl _ _ _ _ _))))))) (nest _ _ _ _ _))))))))))))))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (gl _ _ _ _ _))))))))) _) (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.pushB pushM pullM
  sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (nest _ _ _ _ _)))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF

theorem Lines.One.inverse_after_yzz (w : Word) :
    K (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_FT12F5 pushM pullM sym nest tsen trans eTBF (Frame.pair_5 pushM pullM sym nest tsen trans eTFB eBFT eBTF) (Frame.pair_5 pushM pullM sym nest tsen trans eBFT eTFB eTBF) eBTF _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF eFBT

theorem Lines.One.inverse_before_yz (w : Word) :
    K (tri B B (tri B B (tri B F (tri F F (tri F F (tri F B w)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
    sym _ _ (Root.B12_F5T6F pushM pullM sym nest tsen trans eBTF (Frame.pair_1 pushM pullM sym nest tsen trans eTBF eFBT eBTF) eFTB eFBT _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eFBT

theorem Lines.One.inverse_after_zxx (w : Word) :
    K (tri B T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T B (tri B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_FB12F5 pushM pullM sym nest tsen trans eBTF (Frame.pair_2 pushM pullM sym nest tsen trans eFTB eBTF eTFB) eFTB _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF

theorem Lines.One.inverse_before_zyy (w : Word) :
    K (tri F F (tri F F (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_F10T6F2 pushM pullM sym nest tsen trans (Frame.pair_5 pushM pullM sym nest tsen trans eTFB eBFT eBTF) (Frame.pair_5 pushM pullM sym nest tsen trans eBFT eTFB eTBF) eBTF eBFT _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eFBT

theorem Lines.One.inverse_after_behind_yx (w : Word) :
    K (tri (tri (tri (tri (tri (tri w F T) T T) T T) T F) F F) F F) (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) :=
  have eBFT := Frame.pair_2 pushM pullM sym nest tsen trans eFTB eBTF eTFB
  have eTBF := Frame.pair_1 pushM pullM sym nest tsen trans eFTB eBTF eTFB
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ eBTF) (sym _ _ (gl _ _ _ _ _)))) _) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (gl _ _ _ _ _)) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (tsen _ _ _ _ _) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ eFTB) (sym _ _ (gl _ _ _ _ _)))) _))) (sym _ _ (tsen _ _ _ _ _)))))))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ eBTF) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (pushM _ _ _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (gl _ _ _ _ _)))) _) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _))) (trans _ _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (trans
  _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _))))) (sym _ _ (gl _ _ _ _ _)))))))) (nest _ _ _ _ _))))))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (gl _ _ _ _ _))))))))) _) (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (nest _ _ _ _ _)))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT

theorem Lines.One.inverse_before_zzz (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have eTBF := Frame.mixed_2 pushM pullM sym nest tsen trans eFTB eFBT eTFB
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _) (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _)))))))) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (tsen _ _ _ _ _))))))))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT eTBF

theorem Lines.One.inverse_before_xy (w : Word) :
    K (tri F F (tri F F (tri F T (tri T T (tri T T (tri T F w)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
    sym _ _ (Root.B12_F5B6F pushM pullM sym nest tsen trans eFTB (Frame.pair_2 pushM pullM sym nest tsen trans eBTF eFTB eTBF) eBTF _)

theorem Lines.One.inverse_after_xyx (w : Word) :
    K (tri T F (tri T T (tri T T (tri T T (tri F F (tri F F (tri F T (tri T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have eTFB := Frame.pair_1 pushM pullM sym nest tsen trans eBTF eFTB eTBF
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (gl _ _ _ _ _))))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ eBTF) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen
  trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (gl _ _ _ _ _) (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _))))))) (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (pf _ _ (sym _ _ (nest _ _ _ _ _))) (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (nest _ _ _ _ _))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (nest _ _ _ _ _))) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest
  tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))))))))))))))))))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT

theorem Lines.One.inverse_after_xzz (w : Word) :
    K (tri T B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B T (tri T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have eTBF := Frame.mixed_2 pushM pullM sym nest tsen trans eFTB eFBT eTFB
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _)) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _) (nest _ _ _ _ _))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _
  _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))))))))))))))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF

theorem Lines.One.inverse_after_xy (w : Word) :
    K (tri T F (tri F F (tri F F (tri F T (tri T T (tri T T w)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  have eTFB := Frame.mixed_2 pushM pullM sym nest tsen trans eBTF eBFT eTBF
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF eFBT

theorem Lines.One.inverse_after_zyy (w : Word) :
    K (tri B F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_FT12F5 pushM pullM sym nest tsen trans eTFB eBTF (Frame.pair_1 pushM pullM sym nest tsen trans eTBF eFBT eBTF) eFTB _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
include tri F B T K pushM pullM sym nest tsen trans eBTF

theorem Lines.One.screw3_xz (p : Word) (w : Word) :
    K (tri T T (tri T T (tri T T (tri F p w)))) (tri T T (tri T B (tri T T (tri T p w)))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT eTBF

theorem Lines.One.inverse_after_yxx (w : Word) :
    K (tri F T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T F (tri F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_FB12F5 pushM pullM sym nest tsen trans eFTB (Frame.pair_2 pushM pullM sym nest tsen trans eBTF eFTB eTBF) eBTF _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF eFBT

theorem Lines.One.inverse_after_zyz (w : Word) :
    K (tri B F (tri B B (tri B B (tri B B (tri F F (tri F F (tri F B (tri B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_FTF6T5F5 pushM pullM sym nest tsen trans eTFB eBTF (Frame.pair_1 pushM pullM sym nest tsen trans eTBF eFBT eBTF) eFTB eFBT _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eFBT

theorem Lines.One.inverse_before_xzx (w : Word) :
    K (tri T T (tri T T (tri T B (tri B B (tri B B (tri T T (tri T T (tri T T (tri B T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have eTBF := Frame.pair_1 pushM pullM sym nest tsen trans eFTB eBTF eTFB
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (gl _ _ _ _ _))))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)))) (sym _ _ (gl _ _ _ _ _)))) (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _))))))))))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF

theorem Lines.One.inverse_before_yy (w : Word) :
    K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.p2_zzzzzzzzzzzz Word tri T B F K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b F d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBTF) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTBF) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBFT) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) B B _ _) w

theorem Lines.One.inverse_before_yyx (w : Word) :
    K (tri T T (tri T T (tri T F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have eTFB := Frame.mixed_2 pushM pullM sym nest tsen trans eBTF eBFT eTBF
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _)) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _) (nest _ _ _ _ _))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _
  _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))))))))))))))))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Lines.One.inverse_before_zxy (w : Word) :
    K (tri F F (tri F F (tri F T (tri T T (tri T T (tri B B (tri B B (tri B B (tri T F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_F5B5T6BF pushM pullM sym nest tsen trans eFTB eFBT eBTF eBFT _)

theorem Lines.One.inverse_after_behind_zy (w : Word) :
    K (tri (tri (tri (tri (tri (tri w B F) F F) F F) F B) B B) B B) (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ eTFB) (sym _ _ (gl _ _ _ _ _)))) _) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (gl _ _ _ _ _)) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (tsen _ _ _ _ _) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ eBFT) (sym _ _ (gl _ _ _ _ _)))) _))) (sym _ _ (tsen _ _ _ _ _)))))))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ eTFB) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (pushM _ _ _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (gl _ _ _ _ _)))) _) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _))) (trans _ _ _ (pf _ _ (nest _ _ _ _ _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (pushM _ _ _ _ (tsen _ _ _ _ _)) (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _
  _ (gl _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (gl _ _ _ _ _)))) _) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _))))))))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _)))) (sym _ _ (tsen _ _ _ _ _))))))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (Core.every pushM
  pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _))))) (sym _ _ (gl _ _ _ _ _))))))) (nest _ _ _ _ _))))))))))))))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (gl _ _ _ _ _))))))))) _) (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.pushB pushM pullM
  sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (nest _ _ _ _ _)))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri F B T K pushM pullM sym nest tsen trans eFTB

theorem Lines.One.screw3_xy (p : Word) (w : Word) :
    K (tri T T (tri T T (tri T T (tri B p w)))) (tri T T (tri T F (tri T T (tri T p w)))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Lines.One.inverse_after_behind_zz (w : Word) :
    K (tri (tri (tri (tri (tri (tri w B B) B B) B B) B B) B B) B B) (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (gl _ _ _ _ _))))))))) _))))) (nest _ _ _ _ _))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (gl _ _ _ _ _))))))))) _) (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _
  _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (nest _ _ _ _ _)))))))))))

theorem Lines.One.inverse_after_yzx (w : Word) :
    K (tri F B (tri T T (tri T T (tri T T (tri B B (tri B B (tri B F (tri F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_FTB6T5F5 pushM pullM sym nest tsen trans eTBF eFTB eFBT eBTF eBFT _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF eFBT

theorem Lines.One.inverse_before_yzx (w : Word) :
    K (tri T T (tri T T (tri T B (tri B B (tri B B (tri F F (tri F F (tri F F (tri B T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have eBFT := Frame.pair_1 pushM pullM sym nest tsen trans eTBF eFBT eBTF
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)) (gl _ _ _ _ _))))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eBFT) (sym _ _ (tsen _ _ _ _ _)))) _)))) (sym _ _ (gl _ _ _ _ _)))) (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (nest _ _ _ _
  _))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))))))))))))))))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eFBT

theorem Lines.One.inverse_after_xzx (w : Word) :
    K (tri T B (tri T T (tri T T (tri T T (tri B B (tri B B (tri B T (tri T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have eTBF := Frame.pair_1 pushM pullM sym nest tsen trans eFTB eBTF eTFB
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)) (gl _ _ _ _ _))))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ eFTB) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen
  trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (gl _ _ _ _ _) (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _))))))) (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (pf _ _ (sym _ _ (nest _ _ _ _ _))) (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (nest _ _ _ _ _))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (nest _ _ _ _ _))) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest
  tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))))))))))))))))))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF

theorem Lines.One.inverse_before_zyx (w : Word) :
    K (tri T T (tri T T (tri T F (tri F F (tri F F (tri B B (tri B B (tri B B (tri F T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have eFBT := Frame.pair_5 pushM pullM sym nest tsen trans eBFT eTFB eTBF
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (gl _ _ _ _ _))))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eFBT) (sym _ _ (tsen _ _ _ _ _)))) _)))) (sym _ _ (gl _ _ _ _ _)))) (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (nest _ _ _ _
  _))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (nest _ _ _ _ _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _)))))))))))))))))))))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF eFBT

theorem Lines.One.inverse_after_zzy (w : Word) :
    K (tri B B (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_F2T6F10 pushM pullM sym nest tsen trans eTFB eBTF (Frame.pair_1 pushM pullM sym nest tsen trans eTBF eFBT eBTF) eFTB _)

theorem Lines.One.inverse_before_zyz (w : Word) :
    K (tri B B (tri B B (tri B F (tri F F (tri F F (tri B B (tri B B (tri B B (tri F B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_F5T5F6TF pushM pullM sym nest tsen trans eBTF (Frame.pair_1 pushM pullM sym nest tsen trans eTBF eFBT eBTF) eFTB eFBT _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT eTBF

theorem Lines.One.inverse_before_xyx (w : Word) :
    K (tri T T (tri T T (tri T F (tri F F (tri F F (tri T T (tri T T (tri T T (tri F T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have eTFB := Frame.pair_1 pushM pullM sym nest tsen trans eBTF eFTB eTBF
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)) (gl _ _ _ _ _))))) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)))) (sym _ _ (gl _ _ _ _ _)))) (sym _ _ (gl _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (pf _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (pf _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _))))))))))))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eTBF

theorem Lines.One.screw3_zx (p : Word) (w : Word) :
    K (tri B B (tri B B (tri B B (tri F p w)))) (tri B B (tri B T (tri B B (tri B p w)))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf _ _ (trans _ _ _ (pf _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _))))))))

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT eTBF

theorem Lines.One.inverse_after_yx (w : Word) :
    K (tri F T (tri T T (tri T T (tri T F (tri F F (tri F F w)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
    sym _ _ (Root.B12_FB6F5 pushM pullM sym nest tsen trans eFTB (Frame.pair_2 pushM pullM sym nest tsen trans eBTF eFTB eTBF) eBTF _)

end

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Lines.One.inverse_before_yxz (w : Word) :
    K (tri B B (tri B B (tri B T (tri T T (tri T T (tri F F (tri F F (tri F F (tri T B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sym _ _ (Root.B18_F5B5T6BF pushM pullM sym nest tsen trans eBTF eBFT eFTB eFBT _)

end

end Restated
end Tristar3
