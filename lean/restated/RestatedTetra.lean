module

prelude
public import Core
public import Exchanges
public import Frame
public import Parts
public import Q6
public import Rules
public import Tetra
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

theorem Tetra.sq_de_cubes (W : Word) :
    K (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) W))) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) W))) :=
  @Tristar3.tie_SF_z_x Word tri (tri B B B) (tri T T T) (tri F F F) K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b (tri B B B) d e) (fun a b d e => tsen a b (tri T T T) d e) (fun a b d e => tsen a b (tri F F F) d e) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eTBF eFBT) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eBTF eFTB) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eTFB eBFT) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (tri T T T) (tri T T T) _ _) W

theorem Tetra.sq_ad_cubes (W : Word) :
    K (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) W))) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) W))) :=
  @Tristar3.tie_SF_z_x Word tri (tri F F F) (tri B B B) (tri T T T) K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b (tri F F F) d e) (fun a b d e => tsen a b (tri B B B) d e) (fun a b d e => tsen a b (tri T T T) d e) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eBFT eTFB) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eFBT eTBF) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eBTF eFTB) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (tri B B B) (tri B B B) _ _) W

theorem Tetra.sq_bf_letters (W : Word) :
    K (tri F F (tri F F (tri F F W))) (tri B B (tri B B (tri B B W))) :=
  @Tristar3.tie_SF_z_x Word tri B T F K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b F d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTBF) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBTF) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTFB) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) T T _ _) W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) {a : Word} {d : Word} {f : Word} (g_fad : K (tri f a (tri a a a)) (tri a a (tri a d a))) (g_fda : K (tri f d (tri d d d)) (tri d d (tri d a d))) (g_afd : K (tri a f (tri f f f)) (tri f f (tri f d f)))
include tri K pushM pullM sym nest tsen trans a d f g_fad g_fda g_afd

theorem Tetra.sq_ad (W : Word) :
    K (tri a a (tri a a (tri a a W))) (tri d d (tri d d (tri d d W))) :=
  @Tristar3.Tetra.sq_ad Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest a d f g_fad g_fda g_afd W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Tetra.sq_df_letters (W : Word) :
    K (tri F F (tri F F (tri F F W))) (tri B B (tri B B (tri B B W))) :=
  @Tristar3.tie_SF_z_x Word tri B T F K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b F d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTBF) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBTF) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTFB) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) T T _ _) W

theorem Tetra.sq_ab_letters (W : Word) :
    K (tri T T (tri T T (tri T T W))) (tri F F (tri F F (tri F F W))) :=
  @Tristar3.tie_SF_z_x Word tri F B T K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b T d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBFT) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFBT) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBTF) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) B B _ _) W

theorem Tetra.sq_af_cubes (W : Word) :
    K (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) W))) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) W))) :=
  @Tristar3.tie_SF_z_x Word tri (tri B B B) (tri F F F) (tri T T T) K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b (tri B B B) d e) (fun a b d e => tsen a b (tri F F F) d e) (fun a b d e => tsen a b (tri T T T) d e) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eFBT eTBF) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eBFT eTFB) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eFTB eBTF) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (tri F F F) (tri F F F) _ _) W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) {a : Word} {b : Word} {e : Word} (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a))) (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b))) (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e)))
include tri K pushM pullM sym nest tsen trans a b e g_bae g_abe g_bea

theorem Tetra.sq_ae (W : Word) :
    K (tri a a (tri a a (tri a a W))) (tri e e (tri e e (tri e e W))) :=
  @Tristar3.Tetra.sq_ae Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest a b e g_bae g_abe g_bea W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) {a : Word} {d : Word} {f : Word} (g_daf : K (tri d a (tri a a a)) (tri a a (tri a f a))) (g_adf : K (tri a d (tri d d d)) (tri d d (tri d f d))) (g_afd : K (tri a f (tri f f f)) (tri f f (tri f d f)))
include tri K pushM pullM sym nest tsen trans a d f g_daf g_adf g_afd

theorem Tetra.sq_df (W : Word) :
    K (tri d d (tri d d (tri d d W))) (tri f f (tri f f (tri f f W))) :=
    Rules.laps_mixed pushM pullM sym nest tsen trans g_adf g_afd g_daf W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Tetra.sq_cb_letters (W : Word) :
    K (tri T T (tri T T (tri T T W))) (tri F F (tri F F (tri F F W))) :=
  @Tristar3.tie_SF_z_x Word tri F B T K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b T d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBFT) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFBT) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBTF) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) B B _ _) W

theorem Tetra.sq_cd_letters (W : Word) :
    K (tri T T (tri T T (tri T T W))) (tri F F (tri F F (tri F F W))) :=
  @Tristar3.tie_SF_z_x Word tri F B T K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b T d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBFT) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFBT) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBTF) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) B B _ _) W

theorem Tetra.sq_cf_letters (W : Word) :
    K (tri T T (tri T T (tri T T W))) (tri B B (tri B B (tri B B W))) :=
  @Tristar3.tie_SF_z_x Word tri B F T K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b T d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFBT) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBFT) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFTB) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) F F _ _) W

theorem Tetra.sq_ce_cubes (W : Word) :
    K (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) W))) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) W))) :=
  @Tristar3.tie_SF_z_x Word tri (tri B B B) (tri F F F) (tri T T T) K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b (tri B B B) d e) (fun a b d e => tsen a b (tri F F F) d e) (fun a b d e => tsen a b (tri T T T) d e) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eFBT eTBF) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eBFT eTFB) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eFTB eBTF) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (tri F F F) (tri F F F) _ _) W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) {a : Word} {b : Word} {e : Word} (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a))) (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b))) (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e)))
include tri K pushM pullM sym nest tsen trans a b e g_eab g_eba g_aeb

theorem Tetra.sq_ab (W : Word) :
    K (tri a a (tri a a (tri a a W))) (tri b b (tri b b (tri b b W))) :=
  @Tristar3.Tetra.sq_ab Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest a b e g_eab g_eba g_aeb W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) {c : Word} {d : Word} {e : Word} (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c))) (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d))) (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e)))
include tri K pushM pullM sym nest tsen trans c d e g_ecd g_edc g_ced

theorem Tetra.sq_cd (W : Word) :
    K (tri c c (tri c c (tri c c W))) (tri d d (tri d d (tri d d W))) :=
    Rules.laps_mixed pushM pullM sym nest tsen trans g_ecd g_edc g_ced W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) {a : Word} {b : Word} {e : Word} (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a))) (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b))) (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e)))
include tri K pushM pullM sym nest tsen trans a b e g_bae g_abe g_aeb

theorem Tetra.sq_be (W : Word) :
    K (tri b b (tri b b (tri b b W))) (tri e e (tri e e (tri e e W))) :=
    Rules.laps_mixed pushM pullM sym nest tsen trans g_abe g_aeb g_bae W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Tetra.sq_bf_cubes (W : Word) :
    K (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) W))) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) W))) :=
  @Tristar3.tie_SF_z_x Word tri (tri B B B) (tri T T T) (tri F F F) K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b (tri B B B) d e) (fun a b d e => tsen a b (tri T T T) d e) (fun a b d e => tsen a b (tri F F F) d e) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eTBF eFBT) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eBTF eFTB) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eTFB eBFT) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (tri T T T) (tri T T T) _ _) W

theorem Tetra.sq_be_cubes (W : Word) :
    K (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) W))) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) W))) :=
  @Tristar3.tie_SF_z_x Word tri (tri B B B) (tri T T T) (tri F F F) K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b (tri B B B) d e) (fun a b d e => tsen a b (tri T T T) d e) (fun a b d e => tsen a b (tri F F F) d e) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eTBF eFBT) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eBTF eFTB) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eTFB eBFT) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (tri T T T) (tri T T T) _ _) W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) {a : Word} {d : Word} {f : Word} (g_daf : K (tri d a (tri a a a)) (tri a a (tri a f a))) (g_adf : K (tri a d (tri d d d)) (tri d d (tri d f d))) (g_dfa : K (tri d f (tri f f f)) (tri f f (tri f a f)))
include tri K pushM pullM sym nest tsen trans a d f g_daf g_adf g_dfa

theorem Tetra.sq_af (W : Word) :
    K (tri a a (tri a a (tri a a W))) (tri f f (tri f f (tri f f W))) :=
  @Tristar3.Tetra.sq_af Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest a d f g_daf g_adf g_dfa W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Tetra.sq_de_letters (W : Word) :
    K (tri F F (tri F F (tri F F W))) (tri B B (tri B B (tri B B W))) :=
  @Tristar3.tie_SF_z_x Word tri B T F K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b F d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTBF) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBTF) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTFB) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) T T _ _) W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) {b : Word} {c : Word} {f : Word} (g_bcf : K (tri b c (tri c c c)) (tri c c (tri c f c))) (g_cbf : K (tri c b (tri b b b)) (tri b b (tri b f b))) (g_cfb : K (tri c f (tri f f f)) (tri f f (tri f b f)))
include tri K pushM pullM sym nest tsen trans b c f g_bcf g_cbf g_cfb

theorem Tetra.sq_bf (W : Word) :
    K (tri b b (tri b b (tri b b W))) (tri f f (tri f f (tri f f W))) :=
    Rules.laps_mixed pushM pullM sym nest tsen trans g_cbf g_cfb g_bcf W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Tetra.sq_cd_cubes (W : Word) :
    K (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) W))) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) W))) :=
  @Tristar3.tie_SF_z_x Word tri (tri F F F) (tri B B B) (tri T T T) K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b (tri F F F) d e) (fun a b d e => tsen a b (tri B B B) d e) (fun a b d e => tsen a b (tri T T T) d e) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eBFT eTFB) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eFBT eTBF) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eBTF eFTB) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (tri B B B) (tri B B B) _ _) W

theorem Tetra.sq_cf_cubes (W : Word) :
    K (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) W))) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) W))) :=
  @Tristar3.tie_SF_z_x Word tri (tri B B B) (tri F F F) (tri T T T) K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b (tri B B B) d e) (fun a b d e => tsen a b (tri F F F) d e) (fun a b d e => tsen a b (tri T T T) d e) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eFBT eTBF) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eBFT eTFB) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eFTB eBTF) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (tri F F F) (tri F F F) _ _) W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) {c : Word} {d : Word} {e : Word} (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c))) (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d))) (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e)))
include tri K pushM pullM sym nest tsen trans c d e g_dce g_cde g_ced

theorem Tetra.sq_de (W : Word) :
    K (tri d d (tri d d (tri d d W))) (tri e e (tri e e (tri e e W))) :=
    Rules.laps_mixed pushM pullM sym nest tsen trans g_cde g_ced g_dce W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) {b : Word} {c : Word} {f : Word} (g_bcf : K (tri b c (tri c c c)) (tri c c (tri c f c))) (g_cbf : K (tri c b (tri b b b)) (tri b b (tri b f b))) (g_bfc : K (tri b f (tri f f f)) (tri f f (tri f c f)))
include tri K pushM pullM sym nest tsen trans b c f g_bcf g_cbf g_bfc

theorem Tetra.sq_cf (W : Word) :
    K (tri c c (tri c c (tri c c W))) (tri f f (tri f f (tri f f W))) :=
    Rules.laps_mixed pushM pullM sym nest tsen trans g_bcf g_bfc g_cbf W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Tetra.sq_ce_letters (W : Word) :
    K (tri T T (tri T T (tri T T W))) (tri B B (tri B B (tri B B W))) :=
  @Tristar3.tie_SF_z_x Word tri B F T K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b T d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFBT) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBFT) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFTB) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) F F _ _) W

theorem Tetra.sq_ab_cubes (W : Word) :
    K (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) W))) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) W))) :=
  @Tristar3.tie_SF_z_x Word tri (tri F F F) (tri B B B) (tri T T T) K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b (tri F F F) d e) (fun a b d e => tsen a b (tri B B B) d e) (fun a b d e => tsen a b (tri T T T) d e) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eBFT eTFB) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eFBT eTBF) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eBTF eFTB) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (tri B B B) (tri B B B) _ _) W

theorem Tetra.sq_df_cubes (W : Word) :
    K (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) W))) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) W))) :=
  @Tristar3.tie_SF_z_x Word tri (tri B B B) (tri T T T) (tri F F F) K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b (tri B B B) d e) (fun a b d e => tsen a b (tri T T T) d e) (fun a b d e => tsen a b (tri F F F) d e) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eTBF eFBT) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eBTF eFTB) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eTFB eBFT) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (tri T T T) (tri T T T) _ _) W

theorem Tetra.sq_be_letters (W : Word) :
    K (tri F F (tri F F (tri F F W))) (tri B B (tri B B (tri B B W))) :=
  @Tristar3.tie_SF_z_x Word tri B T F K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b F d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTBF) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBTF) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTFB) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) T T _ _) W

theorem Tetra.sq_ae_letters (W : Word) :
    K (tri T T (tri T T (tri T T W))) (tri B B (tri B B (tri B B W))) :=
  @Tristar3.tie_SF_z_x Word tri B F T K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b T d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFBT) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBFT) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFTB) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) F F _ _) W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) {b : Word} {c : Word} {f : Word} (g_fcb : K (tri f c (tri c c c)) (tri c c (tri c b c))) (g_fbc : K (tri f b (tri b b b)) (tri b b (tri b c b))) (g_cfb : K (tri c f (tri f f f)) (tri f f (tri f b f)))
include tri K pushM pullM sym nest tsen trans b c f g_fcb g_fbc g_cfb

theorem Tetra.sq_cb (W : Word) :
    K (tri c c (tri c c (tri c c W))) (tri b b (tri b b (tri b b W))) :=
  @Tristar3.Tetra.sq_cb Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest b c f g_fcb g_fbc g_cfb W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem Tetra.sq_cb_cubes (W : Word) :
    K (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) W))) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) W))) :=
  @Tristar3.tie_SF_z_x Word tri (tri F F F) (tri B B B) (tri T T T) K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b (tri F F F) d e) (fun a b d e => tsen a b (tri B B B) d e) (fun a b d e => tsen a b (tri T T T) d e) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eBFT eTFB) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eFBT eTBF) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eBTF eFTB) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (tri B B B) (tri B B B) _ _) W

theorem Tetra.sq_ad_letters (W : Word) :
    K (tri T T (tri T T (tri T T W))) (tri F F (tri F F (tri F F W))) :=
  @Tristar3.tie_SF_z_x Word tri F B T K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b T d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBFT) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFBT) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBTF) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) B B _ _) W

theorem Tetra.sq_ae_cubes (W : Word) :
    K (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) W))) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) W))) :=
  @Tristar3.tie_SF_z_x Word tri (tri B B B) (tri F F F) (tri T T T) K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b (tri B B B) d e) (fun a b d e => tsen a b (tri F F F) d e) (fun a b d e => tsen a b (tri T T T) d e) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eFBT eTBF) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eBFT eTFB) (Tristar3.Frame.cubes pushM pullM sym nest tsen trans eFTB eBTF) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (tri F F F) (tri F F F) _ _) W

theorem Tetra.sq_af_letters (W : Word) :
    K (tri T T (tri T T (tri T T W))) (tri B B (tri B B (tri B B W))) :=
  @Tristar3.tie_SF_z_x Word tri B F T K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b T d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFBT) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBFT) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFTB) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) F F _ _) W

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) {c : Word} {d : Word} {e : Word} (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c))) (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d))) (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e)))
include tri K pushM pullM sym nest tsen trans c d e g_dce g_cde g_dec

theorem Tetra.sq_ce (W : Word) :
    K (tri c c (tri c c (tri c c W))) (tri e e (tri e e (tri e e W))) :=
    Rules.laps_mixed pushM pullM sym nest tsen trans g_dce g_dec g_cde W

end

end Restated
end Tristar3
