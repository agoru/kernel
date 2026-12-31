module

prelude
public import Core
public import ENative
public import Exchanges
public import Parts
public import Q6
public import Q6Colour
public import Q6Tower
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

theorem ThmEN.fifth_eFBT (w : Word) :
    K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) w)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri T T (tri T T T)) w)) :=
  @Tristar3.ThmEN.fifth_eFBT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem ThmEN.ccBF (w : Word) :
    K (tri B B (tri B F (tri F F w))) (tri T T (tri T B (tri B B w))) :=
  @Tristar3.ThmEN.ccBF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem ThmEN.cube_eFBT (w : Word) :
    K (tri (tri F F F) (tri B B B) (tri (tri B B B) (tri B B B) w)) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri T T T) w)) :=
  @Tristar3.colour_F_zx Word tri B T F K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => nest a b B d e) (fun a b d e => nest a b F d e) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b F d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTBF) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFBT) w

theorem ThmEN.mid4 (y : Word) (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (x8 : Word) (x9 : Word) (z : Word) :
    K (tri y x1 (tri x2 x3 (tri x4 x5 (tri x6 x7 (tri x8 x9 z))))) (tri y (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 x9)))) z) :=
  @Tristar3.ThmEN.mid4 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest y x1 x2 x3 x4 x5 x6 x7 x8 x9 z

theorem ThmEN.lapC_F (a : Word) (w : Word) :
    K (tri a F (tri T T (tri T T (tri T T w)))) (tri a T (tri T T (tri T T (tri T F w)))) :=
  @Tristar3.ThmEN.lapC_F Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest a w

theorem ThmEN.fifth_eBFT (w : Word) :
    K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) w)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri T T (tri T T T)) w)) :=
  @Tristar3.ThmEN.fifth_eBFT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem ThmEN.cube_eFTB (w : Word) :
    K (tri (tri F F F) (tri T T T) (tri (tri T T T) (tri T T T) w)) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri B B B) w)) :=
  @Tristar3.colour_F_zx Word tri T B F K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => nest a b T d e) (fun a b d e => nest a b F d e) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b F d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBTF) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFTB) w

theorem ThmEN.mid7 (y : Word) (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (x8 : Word) (x9 : Word) (x10 : Word) (x11 : Word) (x12 : Word) (x13 : Word) (x14 : Word) (x15 : Word) (z : Word) :
    K (tri y x1 (tri x2 x3 (tri x4 x5 (tri x6 x7 (tri x8 x9 (tri x10 x11 (tri x12 x13 (tri x14 x15 z)))))))) (tri y (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 x14 x15))))))) z) :=
  @Tristar3.ThmEN.mid7 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest y x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 z

theorem ThmEN.ccTF (w : Word) :
    K (tri T T (tri T F (tri F F w))) (tri B B (tri B T (tri T T w))) :=
  @Tristar3.ThmEN.ccTF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem ThmEN.trefoil_w (w : Word) :
    K (tri (tri T T T) (tri T T T) w) (tri (tri B B B) (tri B B B) w) :=
  @Tristar3.centre1_y_z Word tri F T B K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => nest a b T d e) (fun a b d e => nest a b B d e) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b B d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBFT) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFTB) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFBT) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) F F _ _) w

theorem ThmEN.mid8 (y : Word) (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (x8 : Word) (x9 : Word) (x10 : Word) (x11 : Word) (x12 : Word) (x13 : Word) (x14 : Word) (x15 : Word) (x16 : Word) (x17 : Word) (z : Word) :
    K (tri y x1 (tri x2 x3 (tri x4 x5 (tri x6 x7 (tri x8 x9 (tri x10 x11 (tri x12 x13 (tri x14 x15 (tri x16 x17 z))))))))) (tri y (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 x14 (tri x15 x16 x17)))))))) z) :=
  @Tristar3.ThmEN.mid8 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest y x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 z

theorem ThmEN.lapB_w (w : Word) :
    K (tri B B (tri B B (tri B B w))) (tri T T (tri T T (tri T T w))) :=
  @Tristar3.tie_SF_z_x Word tri T F B K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b B d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFTB) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTFB) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFBT) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) F F _ _) w

theorem ThmEN.cube_eTFB (w : Word) :
    K (tri (tri T T T) (tri F F F) (tri (tri F F F) (tri F F F) w)) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri B B B) w)) :=
  @Tristar3.colour_F_zx Word tri F B T K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => nest a b F d e) (fun a b d e => nest a b T d e) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b T d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBFT) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTFB) w

theorem ThmEN.snoc2 (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (p : Word) (q : Word) :
    K (tri x1 x2 (tri x3 x4 (tri x5 p q))) (tri (tri x1 x2 (tri x3 x4 x5)) p q) :=
  @Tristar3.ThmEN.snoc2 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest x1 x2 x3 x4 x5 p q

theorem ThmEN.n23 (a : Word) (b : Word) (c : Word) (d : Word) (e : Word) :
    K (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  @Tristar3.ThmEN.n23 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest a b c d e

theorem ThmEN.mid2 (y : Word) (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (z : Word) :
    K (tri y x1 (tri x2 x3 (tri x4 x5 z))) (tri y (tri x1 x2 (tri x3 x4 x5)) z) :=
  @Tristar3.ThmEN.mid2 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest y x1 x2 x3 x4 x5 z

theorem ThmEN.lapCF_w (w : Word) :
    K (tri T F (tri T T (tri T T (tri T T w)))) (tri T T (tri T T (tri T T (tri T F w)))) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _))) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (pf _ _ (tsen _ _ _ _ _))))))))

theorem ThmEN.cube_braid :
    K (tri (tri T T T) (tri F F F) (tri (tri T T T) T T)) (tri (tri F F F) (tri T T T) (tri (tri F F F) T T)) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _))))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (Core.behind pushM pullM sym nest tsen trans (trans _ _ _
  (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _))) (nest _ _ _ _ _))))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (nest _ _ _ _ _))) (nest _ _ _ _ _))) (tsen _ _ _ _ _))))))))

theorem ThmEN.mid10 (y : Word) (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (x8 : Word) (x9 : Word) (x10 : Word) (x11 : Word) (x12 : Word) (x13 : Word) (x14 : Word) (x15 : Word) (x16 : Word) (x17 : Word) (x18 : Word) (x19 : Word) (x20 : Word) (x21 : Word) (z : Word) :
    K (tri y x1 (tri x2 x3 (tri x4 x5 (tri x6 x7 (tri x8 x9 (tri x10 x11 (tri x12 x13 (tri x14 x15 (tri x16 x17 (tri x18 x19 (tri x20 x21 z))))))))))) (tri y (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 x14 (tri x15 x16 (tri x17 x18 (tri x19 x20 x21)))))))))) z) :=
  @Tristar3.ThmEN.mid10 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest y x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 z

theorem ThmEN.lapF (w : Word) :
    K (tri F F (tri F F (tri F F w))) (tri T T (tri T T (tri T T w))) :=
  @Tristar3.ThmEN.lapF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem ThmEN.cube_eBFT (w : Word) :
    K (tri (tri B B B) (tri F F F) (tri (tri F F F) (tri F F F) w)) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri T T T) w)) :=
  @Tristar3.colour_F_zx Word tri F T B K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => nest a b F d e) (fun a b d e => nest a b B d e) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b B d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTFB) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBFT) w

theorem ThmEN.glue (a : Word) (b : Word) (c : Word) (d : Word) (e : Word) :
    K (tri (tri a b c) d e) (tri a b (tri c d e)) :=
  @Tristar3.ThmEN.glue Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest a b c d e

theorem ThmEN.ccTB (w : Word) :
    K (tri T T (tri T B (tri B B w))) (tri F F (tri F T (tri T T w))) :=
  @Tristar3.ThmEN.ccTB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem ThmEN.snoc3 (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (p : Word) (q : Word) :
    K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 p q)))) (tri (tri x1 x2 (tri x3 x4 (tri x5 x6 x7))) p q) :=
  @Tristar3.ThmEN.snoc3 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest x1 x2 x3 x4 x5 x6 x7 p q

theorem ThmEN.artin_w (a : Word) (w : Word) :
    K (tri B B (tri B B (tri T T (tri T T (tri T T (tri B B (tri B B (tri B B (tri B B (tri T T (tri T a w))))))))))) (tri T T (tri T B (tri B B (tri B B (tri B B (tri B T (tri T T (tri T T (tri T B (tri B B (tri B a w))))))))))) :=
    Place.p346 pushM pullM sym nest tsen trans (Root.B4F6B8F3_F3B8F6B4 pushM pullM sym nest tsen trans eBTF eBFT eTBF eTFB eFBT eFTB)

theorem ThmEN.mid1 (y : Word) (x1 : Word) (x2 : Word) (x3 : Word) (z : Word) :
    K (tri y x1 (tri x2 x3 z)) (tri y (tri x1 x2 x3) z) :=
  @Tristar3.ThmEN.mid1 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest y x1 x2 x3 z

theorem ThmEN.fifth_eTBF (w : Word) :
    K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) w)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri F F (tri F F F)) w)) :=
  @Tristar3.ThmEN.fifth_eTBF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem ThmEN.cube_eTBF (w : Word) :
    K (tri (tri T T T) (tri B B B) (tri (tri B B B) (tri B B B) w)) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri F F F) w)) :=
  @Tristar3.colour_F_zx Word tri B F T K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => nest a b B d e) (fun a b d e => nest a b T d e) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b T d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFBT) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTBF) w

theorem ThmEN.lapF_w (w : Word) :
    K (tri F F (tri F F (tri F F w))) (tri T T (tri T T (tri T T w))) :=
  @Tristar3.ThmEN.lapF_w Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem ThmEN.ccFB (w : Word) :
    K (tri F F (tri F B (tri B B w))) (tri T T (tri T F (tri F F w))) :=
  @Tristar3.ThmEN.ccFB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem ThmEN.mid9 (y : Word) (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (x8 : Word) (x9 : Word) (x10 : Word) (x11 : Word) (x12 : Word) (x13 : Word) (x14 : Word) (x15 : Word) (x16 : Word) (x17 : Word) (x18 : Word) (x19 : Word) (z : Word) :
    K (tri y x1 (tri x2 x3 (tri x4 x5 (tri x6 x7 (tri x8 x9 (tri x10 x11 (tri x12 x13 (tri x14 x15 (tri x16 x17 (tri x18 x19 z)))))))))) (tri y (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 x14 (tri x15 x16 (tri x17 x18 x19))))))))) z) :=
  @Tristar3.ThmEN.mid9 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest y x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 z

theorem ThmEN.fifth_eFTB (w : Word) :
    K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) w)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri B B (tri B B B)) w)) :=
  @Tristar3.ThmEN.fifth_eFTB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem ThmEN.fifth_eTFB (w : Word) :
    K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) w)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri B B (tri B B B)) w)) :=
  @Tristar3.ThmEN.fifth_eTFB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem ThmEN.refl (u : Word) :
    K u u :=
  @Tristar3.ThmEN.refl Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest u

theorem ThmEN.snoc1 (x1 : Word) (x2 : Word) (x3 : Word) (p : Word) (q : Word) :
    K (tri x1 x2 (tri x3 p q)) (tri (tri x1 x2 x3) p q) :=
  @Tristar3.ThmEN.snoc1 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest x1 x2 x3 p q

theorem ThmEN.cube_braid_w (a : Word) (w : Word) :
    K (tri (tri T T T) (tri F F F) (tri (tri T T T) a w)) (tri (tri F F F) (tri T T T) (tri (tri F F F) a w)) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _))))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (sym _ _ (nest _ _ _ _ _)) (Core.behind pushM pullM sym nest tsen trans (trans _ _ _
  (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _))) (nest _ _ _ _ _))))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (pushM _ _ _ _ (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (sym _ _ (nest _ _ _ _ _))) (nest _ _ _ _ _))) (tsen _ _ _ _ _))))))))

theorem ThmEN.cube_eBTF (w : Word) :
    K (tri (tri B B B) (tri T T T) (tri (tri T T T) (tri T T T) w)) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri F F F) w)) :=
  @Tristar3.ThmEN.cube_eBTF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem ThmEN.lapC_B (a : Word) (w : Word) :
    K (tri a B (tri T T (tri T T (tri T T w)))) (tri a T (tri T T (tri T T (tri T B w)))) :=
  @Tristar3.ThmEN.lapC_F Word tri B F T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eFTB eBTF eTBF eFBT eTFB eBFT (Tristar3.PreludeLines.meet_of sym trans) nest a w

theorem ThmEN.lapCB_w (w : Word) :
    K (tri T B (tri T T (tri T T (tri T T w)))) (tri T T (tri T T (tri T T (tri T B w)))) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _))) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (pf _ _ (tsen _ _ _ _ _))))))))

theorem ThmEN.mid3 (y : Word) (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (z : Word) :
    K (tri y x1 (tri x2 x3 (tri x4 x5 (tri x6 x7 z)))) (tri y (tri x1 x2 (tri x3 x4 (tri x5 x6 x7))) z) :=
  @Tristar3.ThmEN.mid3 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest y x1 x2 x3 x4 x5 x6 x7 z

theorem ThmEN.fifth_eBTF (w : Word) :
    K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) w)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri F F (tri F F F)) w)) :=
  @Tristar3.ThmEN.fifth_eBTF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem ThmEN.mid6 (y : Word) (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (x8 : Word) (x9 : Word) (x10 : Word) (x11 : Word) (x12 : Word) (x13 : Word) (z : Word) :
    K (tri y x1 (tri x2 x3 (tri x4 x5 (tri x6 x7 (tri x8 x9 (tri x10 x11 (tri x12 x13 z))))))) (tri y (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 x13)))))) z) :=
  @Tristar3.ThmEN.mid6 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest y x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 z

theorem ThmEN.mid5 (y : Word) (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (x8 : Word) (x9 : Word) (x10 : Word) (x11 : Word) (z : Word) :
    K (tri y x1 (tri x2 x3 (tri x4 x5 (tri x6 x7 (tri x8 x9 (tri x10 x11 z)))))) (tri y (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 x11))))) z) :=
  @Tristar3.ThmEN.mid5 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest y x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 z

end

end Restated
end Tristar3
