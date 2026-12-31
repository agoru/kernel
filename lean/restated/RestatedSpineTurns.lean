module

prelude
public import Exchanges
public import Parts
public import SpineTurns

/-! Theorems over the twelve lines of the prelude. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000

namespace Tristar3
namespace Restated

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
include tri K F B T pushM pullM sym nest tsen trans eBTF

theorem Spine.Centre.turn1_c (w : Word) :
    K (tri B B (tri B T (tri T T w))) (tri T T (tri T F (tri F F w))) :=
  @Tristar3.Spine.Centre.turn1_c Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBTF w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri K F B T pushM pullM sym nest tsen trans eFTB

theorem Spine.Centre.turn_TB (Y : Word) :
    K (tri (tri F F F) (tri T T T) Y) (tri (tri T T T) (tri B B B) Y) :=
  @Tristar3.Spine.Centre.turn_TB Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFTB Y

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
include tri K F B T pushM pullM sym nest tsen trans eBTF

theorem Spine.Centre.turn_TF (w : Word) :
    K (tri (tri B B B) (tri T T T) w) (tri (tri T T T) (tri F F F) w) :=
  @Tristar3.Spine.Centre.turn_TF Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBTF w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
include tri K F B T pushM pullM sym nest tsen trans eBFT

theorem Spine.Centre.turn2_b (w : Word) :
    K (tri B B (tri B F (tri F F w))) (tri F F (tri F T (tri T T w))) :=
  @Tristar3.Spine.Centre.turn2_b Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBFT w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri K F B T pushM pullM sym nest tsen trans eBTF eFTB eBFT eFBT

theorem Spine.Centre.cube1 (w : Word) :
    K (tri T T (tri T F (tri F F (tri T T (tri T F (tri F F (tri T T (tri T F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  @Tristar3.Spine.Centre.cube1 Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBTF eFTB eBFT eFBT w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri K F B T pushM pullM sym nest tsen trans eFBT

theorem Spine.Centre.turn1_b (w : Word) :
    K (tri F F (tri F B (tri B B w))) (tri B B (tri B T (tri T T w))) :=
  @Tristar3.Spine.Centre.turn1_b Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFBT w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri K F B T pushM pullM sym nest tsen trans eTBF

theorem Spine.Centre.turn_BF (Y : Word) :
    K (tri (tri T T T) (tri B B B) Y) (tri (tri B B B) (tri F F F) Y) :=
  @Tristar3.Spine.Centre.turn_BF Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eTBF Y

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eTFB

theorem Spine.Centre.turn1_a (w : Word) :
    K (tri T T (tri T F (tri F F w))) (tri F F (tri F B (tri B B w))) :=
  @Tristar3.Spine.Centre.turn1_a Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eTFB w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri K F B T pushM pullM sym nest tsen trans eFTB eTBF

theorem Spine.Centre.turn_cycle (Y : Word) :
    K (tri (tri F F F) (tri T T T) Y) (tri (tri B B B) (tri F F F) Y) :=
  @Tristar3.Spine.Centre.turn_cycle Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFTB eTBF Y

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
include tri K F B T pushM pullM sym nest tsen trans eBFT

theorem Spine.Centre.turn_FT (Y : Word) :
    K (tri (tri B B B) (tri F F F) Y) (tri (tri F F F) (tri T T T) Y) :=
  @Tristar3.Spine.Centre.turn_FT Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBFT Y

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri K F B T pushM pullM sym nest tsen trans eFTB eBFT eFBT

theorem Spine.Centre.lapB (w : Word) :
    K (tri B B (tri B B (tri B B w))) (tri T T (tri T T (tri T T w))) :=
  @Tristar3.Spine.Centre.lapB Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFTB eBFT eFBT w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri K F B T pushM pullM sym nest tsen trans eBTF eBFT eFBT

theorem Spine.Centre.lapF (w : Word) :
    K (tri F F (tri F F (tri F F w))) (tri T T (tri T T (tri T T w))) :=
  @Tristar3.Spine.Centre.lapF Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBTF eBFT eFBT w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri K F B T pushM pullM sym nest tsen trans eFBT

theorem Spine.Centre.turn_BT (Y : Word) :
    K (tri (tri F F F) (tri B B B) Y) (tri (tri B B B) (tri T T T) Y) :=
  @Tristar3.Spine.Centre.turn_BT Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFBT Y

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri K F B T pushM pullM sym nest tsen trans eFTB eBFT eFBT

theorem Spine.Centre.prod12 (w : Word) :
    K (tri T T (tri T F (tri F F (tri T T (tri T B (tri B B w)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Spine.Centre.prod12 Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFTB eBFT eFBT w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri K F B T pushM pullM sym nest tsen trans eFTB

theorem Spine.Centre.turn2_c (w : Word) :
    K (tri F F (tri F T (tri T T w))) (tri T T (tri T B (tri B B w))) :=
  @Tristar3.Spine.Centre.turn2_c Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFTB w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eBTF eTFB

theorem Spine.Centre.turn_cycle_mirror (Y : Word) :
    K (tri (tri B B B) (tri T T T) Y) (tri (tri F F F) (tri B B B) Y) :=
  @Tristar3.Spine.Centre.turn_cycle_mirror Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eBTF eTFB Y

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri K F B T pushM pullM sym nest tsen trans eTBF

theorem Spine.Centre.turn2_a (w : Word) :
    K (tri T T (tri T B (tri B B w))) (tri B B (tri B F (tri F F w))) :=
  @Tristar3.Spine.Centre.turn2_a Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eTBF w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K F B T pushM pullM sym nest tsen trans eTFB

theorem Spine.Centre.turn_FB (w : Word) :
    K (tri (tri T T T) (tri F F F) w) (tri (tri F F F) (tri B B B) w) :=
  @Tristar3.Spine.Centre.turn_FB Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eTFB w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F : Word} {B : Word} {T : Word} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
include tri K F B T pushM pullM sym nest tsen trans eFTB eBFT

theorem Spine.Centre.square1 (w : Word) :
    K (tri T T (tri T F (tri F F (tri T T (tri T F (tri F F w)))))) (tri T T (tri T T (tri T T (tri T T (tri T B (tri B B w)))))) :=
  @Tristar3.Spine.Centre.square1 Word tri K F B T pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest eFTB eBFT w

end

end Restated
end Tristar3
