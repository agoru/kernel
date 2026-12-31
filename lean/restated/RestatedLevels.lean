module

prelude
public import Core
public import Frame
public import Parts
public import Q6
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
variable {Word : Type} {tri : Word → Word → Word → Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (trans : ∀ (a b c : Word), K a b → K b c → K a c)
include tri T K pushM pullM sym nest trans

theorem Reproof.Levels.pass1_T :
    K (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) :=
  Place.same pullM sym nest trans _

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB

theorem Reproof.Levels.pass1_B :
    K (tri B T (tri T T (tri T T T))) (tri T T (tri T T (tri T T B))) :=
    sym _ _ (Root.B6F_FB6 pushM pullM sym nest tsen trans eBTF eFTB)

theorem Reproof.Levels.pass5_F :
    K (tri (tri F F (tri F F F)) T (tri T T (tri T T T))) (tri T T (tri T T (tri T T (tri F F (tri F F F))))) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _))))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (tsen _ _ _ _ _))))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (pf _ _ (sym _ _ (nest _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _))
  (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _))) (nest _ _ _ _ _)))))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (pushM _ _ _ _ (sym _ _ (nest _ _ _ _ _))) (trans _ _ _ (tsen _ _ _ _ _) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _)))) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (pf _ _ (sym _ _ (nest _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (nest _ _ _ _ _)))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _
  _)))))))))))))))))))))))))

theorem Reproof.Levels.pass1_F :
    K (tri F T (tri T T (tri T T T))) (tri T T (tri T T (tri T T F))) :=
    sym _ _ (Root.B6F_FB6 pushM pullM sym nest tsen trans eFTB eBTF)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eBFT eFBT

theorem Reproof.Levels.six1_B (w : Word) :
    K (tri B B (tri B B (tri B B w))) (tri T T (tri T T (tri T T w))) :=
  @Tristar3.tie_SF_z_x Word tri T F B K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b B d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFTB) (Tristar3.Core.every4 pushM pullM sym nest tsen trans (Tristar3.Frame.mixed_2 pushM pullM sym nest tsen trans (Tristar3.Frame.mixed_2 pushM pullM sym nest tsen trans eFBT eFTB eBFT) eBFT (Tristar3.Frame.mixed_1 pushM pullM sym nest tsen trans eFBT eFTB eBFT))) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFBT) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) F F _ _) w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB

theorem Reproof.Levels.pass3_F :
    K (tri (tri F F F) T (tri T T (tri T T T))) (tri T T (tri T T (tri T T (tri F F F)))) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _))))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _))) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (pf _ _ (sym _ _ (nest _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (nest _ _ _ _ _)))) (trans _
  _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _))))))))))))))))))

theorem Reproof.Levels.pass3_B :
    K (tri (tri B B B) T (tri T T (tri T T T))) (tri T T (tri T T (tri T T (tri B B B)))) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _))))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _))) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (pf _ _ (sym _ _ (nest _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (nest _ _ _ _ _)))) (trans _
  _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _ _))))))))))))))))))

theorem Reproof.Levels.pass5_B :
    K (tri (tri B B (tri B B B)) T (tri T T (tri T T T))) (tri T T (tri T T (tri T T (tri B B (tri B B B))))) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _))))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (tsen _ _ _ _ _))))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (pf _ _ (sym _ _ (nest _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _))
  (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _))) (nest _ _ _ _ _)))))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (pushM _ _ _ _ (sym _ _ (nest _ _ _ _ _))) (trans _ _ _ (tsen _ _ _ _ _) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _)))) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (pf _ _ (sym _ _ (nest _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (nest _ _ _ _ _)))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (nest _ _ _ _ _)) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (trans _ _ _ (nest _ _ _ _ _) (tsen _ _ _ _
  _)))))))))))))))))))))))))

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eFBT

theorem Reproof.Levels.six1_F (w : Word) :
    K (tri F F (tri F F (tri F F w))) (tri T T (tri T T (tri T T w))) :=
  @Tristar3.tie_SF_z_x Word tri T B F K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b F d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBTF) (Tristar3.Core.every4 pushM pullM sym nest tsen trans (Tristar3.Frame.mixed_3 pushM pullM sym nest tsen trans eBFT eBTF eFBT)) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBFT) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) B B _ _) w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c)
include tri T K pushM pullM sym nest tsen trans

theorem Reproof.Levels.pass5_T :
    K (tri (tri T T (tri T T T)) T (tri T T (tri T T T))) (tri T T (tri T T (tri T T (tri T T (tri T T T))))) :=
    sym _ _ (Place.p055 pushM pullM sym nest tsen trans)

theorem Reproof.Levels.pass3_T :
    K (tri (tri T T T) T (tri T T (tri T T T))) (tri T T (tri T T (tri T T (tri T T T)))) :=
    sym _ _ (Place.p026 pushM pullM sym nest tsen trans)

end

end Restated
end Tristar3
