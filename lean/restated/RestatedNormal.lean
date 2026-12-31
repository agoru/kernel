module

prelude
public import Core
public import Frame
public import Parts
public import Q6
public import Q6Rows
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
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFBT

theorem Reproof.Normal.move_S_T :
    K (tri T T (tri T B (tri B B T))) (tri B T (tri T T (tri B B B))) :=
    Root.B3F3B_FB3F3_2 pushM pullM sym nest tsen trans eBTF eFBT

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri F B T K pushM pullM sym nest tsen trans eTFB

theorem Reproof.Normal.move_R_B :
    K (tri T T (tri T F (tri F F B))) (tri T T (tri T T (tri F F F))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eTFB) (sym _ _ (tsen _ _ _ _ _)))) _)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
include tri F B T K pushM pullM sym nest tsen trans eBTF

theorem Reproof.Normal.join_z_x (w : Word) :
    K (tri B B (tri B T (tri T T w))) (tri T T (tri T F (tri F F w))) :=
  @Tristar3.hub6_zzzxxx Word tri T F B K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b F d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBTF) w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eBFT eFBT

theorem Reproof.Normal.join_y_S :
    K (tri F F (tri F T (tri T T (tri B B B)))) (tri T T (tri T T (tri T T (tri T T T)))) :=
    sym _ _ (Root.B9_F3B3T3 pushM pullM sym nest tsen trans eFTB eFBT (Frame.mixed_2 pushM pullM sym nest tsen trans eFBT eFTB eBFT))

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT

theorem Reproof.Normal.join_y_R :
    K (tri F F (tri F T (tri T T (tri F F F)))) (tri B B (tri B T (tri T T (tri T T T)))) :=
    Root.B3F3B3_T3F6 pushM pullM sym nest tsen trans eFTB (Frame.pair_5 pushM pullM sym nest tsen trans eFTB eBTF eBFT) (Frame.pair_6 pushM pullM sym nest tsen trans eFTB eBTF eBFT) eBFT

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eFBT

theorem Reproof.Normal.join_z_S :
    K (tri B B (tri B T (tri T T (tri B B B)))) (tri F F (tri F T (tri T T (tri T T T)))) :=
    Root.B3F3B3_T3F6 pushM pullM sym nest tsen trans eBTF (Frame.pair_5 pushM pullM sym nest tsen trans eBTF eFTB eFBT) (Frame.pair_6 pushM pullM sym nest tsen trans eBTF eFTB eFBT) eFBT

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
include tri F B T K pushM pullM sym nest tsen trans eBFT

theorem Reproof.Normal.move_y_T (w : Word) :
    K (tri F F (tri F T w)) (tri B F (tri F F w)) :=
  @Tristar3.tie_F_yyyz Word tri B F T K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBFT) w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri F B T K pushM pullM sym nest tsen trans eFTB

theorem Reproof.Normal.join_y_x (w : Word) :
    K (tri F F (tri F T (tri T T w))) (tri T T (tri T B (tri B B w))) :=
  @Tristar3.hub6_zzzxxx Word tri T B F K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b B d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFTB) w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c)
include tri K pushM pullM sym nest tsen trans

theorem Reproof.Normal.regroup_behind (u : Word) (p1 : Word) (p2 : Word) (p3 : Word) (p4 : Word) (t : Word) :
    K (tri (tri (tri u p1 p2) p3 p4) t t) (tri u (tri p1 p2 (tri p3 p4 t)) t) :=
    sym _ _ (Place.p389 pushM pullM sym nest tsen trans)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFBT

theorem Reproof.Normal.move_z_T (w : Word) :
    K (tri B B (tri B T w)) (tri F B (tri B B w)) :=
  @Tristar3.tie_F_yyyz Word tri F B T K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFBT) w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eBFT

theorem Reproof.Normal.join_z_y (w : Word) :
    K (tri B B (tri B F (tri F F w))) (tri T T (tri T B (tri B B w))) :=
    sym _ _ (Root.B3F3_F3T3 pushM pullM sym nest tsen trans eBFT eFTB _)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eFBT

theorem Reproof.Normal.join_y_y (w : Word) :
    K (tri F F (tri F F (tri F F w))) (tri T T (tri T T (tri T T w))) :=
  @Tristar3.tie_SF_z_x Word tri T B F K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b B d e) (fun a b d e => tsen a b F d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBTF) (Tristar3.Core.every4 pushM pullM sym nest tsen trans (Tristar3.Frame.mixed_3 pushM pullM sym nest tsen trans eBFT eBTF eFBT)) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBFT) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) B B _ _) w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c)
include tri K pushM pullM sym nest tsen trans

theorem Reproof.Normal.regroup_middle (p1 : Word) (p2 : Word) (p3 : Word) (p4 : Word) (t : Word) (w : Word) :
    K (tri t (tri (tri t p1 p2) p3 p4) w) (tri t t (tri p1 p2 (tri p3 p4 w))) :=
    sym _ _ (Place.p321 pushM pullM sym nest tsen trans)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri F B T K pushM pullM sym nest tsen trans eTFB

theorem Reproof.Normal.move_y_B (w : Word) :
    K (tri F F (tri F B w)) (tri T F (tri F F w)) :=
  @Tristar3.tie_F_yyyz Word tri T F B K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTFB) w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFBT

theorem Reproof.Normal.join_y_z (w : Word) :
    K (tri F F (tri F B (tri B B w))) (tri T T (tri T F (tri F F w))) :=
    sym _ _ (Root.B3F3_F3T3 pushM pullM sym nest tsen trans eFBT eBTF _)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eTBF

theorem Reproof.Normal.move_z_F (w : Word) :
    K (tri B B (tri B F w)) (tri T B (tri B B w)) :=
  @Tristar3.tie_F_yyyz Word tri T B F K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eTBF) w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eBFT

theorem Reproof.Normal.move_R_T :
    K (tri T T (tri T F (tri F F T))) (tri F T (tri T T (tri F F F))) :=
    Root.B3F3B_FB3F3_2 pushM pullM sym nest tsen trans eFTB eBFT

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eFTB eBFT eFBT

theorem Reproof.Normal.join_z_z (w : Word) :
    K (tri B B (tri B B (tri B B w))) (tri T T (tri T T (tri T T w))) :=
  @Tristar3.tie_SF_z_x Word tri T F B K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (fun h1 h2 h3 => trans _ _ _ (Tristar3.PreludeLines.pushB_of pushM pullM sym tsen trans _ _ _ _ h1) (trans _ _ _ (pushM _ _ _ _ h2) (Tristar3.PreludeLines.pushF_of pushM pullM sym nest trans _ _ _ _ h3))) (fun a b d e => tsen a b T d e) (fun a b d e => tsen a b F d e) (fun a b d e => tsen a b B d e) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFTB) (Tristar3.Core.every4 pushM pullM sym nest tsen trans (Tristar3.Frame.mixed_2 pushM pullM sym nest tsen trans (Tristar3.Frame.mixed_2 pushM pullM sym nest tsen trans eFBT eFTB eBFT) eBFT (Tristar3.Frame.mixed_1 pushM pullM sym nest tsen trans eFBT eFTB eBFT))) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFBT) ((Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) F F _ _) w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri F B T K pushM pullM sym nest tsen trans eFTB

theorem Reproof.Normal.move_S_B :
    K (tri T T (tri T B (tri B B B))) (tri F T (tri T T (tri B B B))) :=
    Root.B3F_TB3 pushM pullM sym nest tsen trans eFTB _

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri F B T K pushM pullM sym nest tsen trans eTBF

theorem Reproof.Normal.move_S_F :
    K (tri T T (tri T B (tri B B F))) (tri T T (tri T T (tri B B B))) :=
  Core.pushF pushM pullM sym nest tsen trans _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ eTBF) (sym _ _ (tsen _ _ _ _ _)))) _)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB

theorem Reproof.Normal.join_x_S :
    K (tri T T (tri T T (tri T T (tri B B B)))) (tri B B (tri B T (tri T T (tri T T T)))) :=
    Root.B6F3_F3B6 pushM pullM sym nest tsen trans eBTF eFTB

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
include tri F B T K pushM pullM sym nest tsen trans eBTF

theorem Reproof.Normal.move_R_F :
    K (tri T T (tri T F (tri F F F))) (tri B T (tri T T (tri F F F))) :=
    Root.B3F_TB3 pushM pullM sym nest tsen trans eBTF _

theorem Reproof.Normal.move_x_F (w : Word) :
    K (tri T T (tri T F w)) (tri B T (tri T T w)) :=
  @Tristar3.tie_F_yyyz Word tri B T F K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eBTF) w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eFBT

theorem Reproof.Normal.join_z_R :
    K (tri B B (tri B T (tri T T (tri F F F)))) (tri T T (tri T T (tri T T (tri T T T)))) :=
    sym _ _ (Root.B9_F3B3T3 pushM pullM sym nest tsen trans eBTF eBFT (Frame.mixed_2 pushM pullM sym nest tsen trans eBFT eBTF eFBT))

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri F B T K pushM pullM sym nest tsen trans eFTB

theorem Reproof.Normal.move_x_B (w : Word) :
    K (tri T T (tri T B w)) (tri F T (tri T T w)) :=
  @Tristar3.tie_F_yyyz Word tri F T B K (Tristar3.PreludeLines.refl_of pullM sym nest trans) (fun h1 h2 => trans _ _ _ (sym _ _ h1) h2) (Tristar3.Core.every4 pushM pullM sym nest tsen trans eFTB) w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB

theorem Reproof.Normal.join_x_R :
    K (tri T T (tri T T (tri T T (tri F F F)))) (tri F F (tri F T (tri T T (tri T T T)))) :=
    Root.B6F3_F3B6 pushM pullM sym nest tsen trans eFTB eBTF

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (trans : ∀ (a b c : Word), K a b → K b c → K a c)
include tri T K pushM pullM sym nest trans

theorem Reproof.Normal.join_x_x (w : Word) :
    K (tri T T (tri T T (tri T T w))) (tri T T (tri T T (tri T T w))) :=
  Place.same pullM sym nest trans _

end

end Restated
end Tristar3
