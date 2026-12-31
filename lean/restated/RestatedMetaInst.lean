module

prelude
public import Exchanges
public import MetaInst
public import Parts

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

theorem MetaInst.pass_y :
    K (tri (tri T (tri T T T) T) T F) (tri F (tri T (tri T T T) T) T) :=
  @Tristar3.MetaInst.pass_y Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem MetaInst.lam_oxzyc (w : Word) :
    K (tri (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri F B T) w) (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T w) :=
  @Tristar3.MetaInst.lam_oxzyc Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.lam_ooyyxczyc (w : Word) :
    K (tri (tri (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri F B (tri T F F)) w) (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))))) T w) :=
  @Tristar3.MetaInst.lam_ooyyxczyc Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.six5 (a : Word) (w : Word) :
    K (tri (tri a (tri a a a) a) a w) (tri a a (tri a a (tri a a w))) :=
  @Tristar3.MetaInst.six5 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest a w

theorem MetaInst.lam_oyzxc (w : Word) :
    K (tri (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri T B F) w) (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T w) :=
  @Tristar3.MetaInst.lam_oyzxc Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.lam_oxzoyyxcc (w : Word) :
    K (tri (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T))) (tri (tri T F F) B T) w) (tri (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T w) :=
  @Tristar3.MetaInst.lam_oxzoyyxcc Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.lam_oyzoxyycc (w : Word) :
    K (tri (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))) (tri (tri F F T) B F) w) (tri (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T w) :=
  @Tristar3.MetaInst.lam_oyzoxyycc Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.lam_oyxxc (w : Word) :
    K (tri (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri T T F) w) (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T w) :=
  @Tristar3.MetaInst.lam_oyxxc Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.lam_oxyyc (w : Word) :
    K (tri (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri F F T) w) (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T w) :=
  @Tristar3.MetaInst.lam_oxyyc Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.lam_z (w : Word) :
    K (tri (tri B (tri B B B) B) B w) (tri (tri T (tri T T T) T) T w) :=
  @Tristar3.MetaInst.lam_z Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.pass_z :
    K (tri (tri T (tri T T T) T) T B) (tri B (tri T (tri T T T) T) T) :=
  @Tristar3.MetaInst.pass_z Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem MetaInst.lam_oxyzc (w : Word) :
    K (tri (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri B F T) w) (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T w) :=
  @Tristar3.MetaInst.lam_oxyzc Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.lam_ooxyyczxc (w : Word) :
    K (tri (tri (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri T B (tri F F T)) w) (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))))) T w) :=
  @Tristar3.MetaInst.lam_ooxyyczxc Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.pass_x :
    K (tri (tri T (tri T T T) T) T T) (tri T (tri T (tri T T T) T) T) :=
  @Tristar3.MetaInst.pass_x Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem MetaInst.lam_oxoyzycxc (w : Word) :
    K (tri (tri (tri T (tri T T T) T) (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri T (tri T T T) T)) (tri T (tri F B F) T) w) (tri (tri (tri T (tri T T T) T) T (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T (tri T (tri T T T) T))) T w) :=
  @Tristar3.MetaInst.lam_oxoyzycxc Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.lam_oyyxc (w : Word) :
    K (tri (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri T F F) w) (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T w) :=
  @Tristar3.MetaInst.lam_oyyxc Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.lam_y (w : Word) :
    K (tri (tri F (tri F F F) F) F w) (tri (tri T (tri T T T) T) T w) :=
  @Tristar3.MetaInst.lam_y Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.lam_ooyzxcyyc (w : Word) :
    K (tri (tri (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri F F (tri T B F)) w) (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))))) T w) :=
  @Tristar3.MetaInst.lam_ooyzxcyyc Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.lam_oxozyxcoxyzcc (w : Word) :
    K (tri (tri (tri T (tri T T T) T) (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) (tri (tri B F T) (tri T F B) T) w) (tri (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T (tri T (tri T T T) T))) T w) :=
  @Tristar3.MetaInst.lam_oxozyxcoxyzcc Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.lam_oyyoxzycc (w : Word) :
    K (tri (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) (tri (tri F B T) F F) w) (tri (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T w) :=
  @Tristar3.MetaInst.lam_oyyoxzycc Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.lam_oyzyc (w : Word) :
    K (tri (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri F B F) w) (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T w) :=
  @Tristar3.MetaInst.lam_oyzyc Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.lam_x (w : Word) :
    K (tri (tri T (tri T T T) T) T w) (tri (tri T (tri T T T) T) T w) :=
  @Tristar3.MetaInst.lam_x Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.lam_ozyxc (w : Word) :
    K (tri (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri T F B) w) (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T w) :=
  @Tristar3.MetaInst.lam_ozyxc Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.lam_oozoyxxczcyxc (w : Word) :
    K (tri (tri (tri (tri B (tri B B B) B) (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri B (tri B B B) B)) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri T F (tri B (tri T T F) B)) w) (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T (tri T (tri T T T) T))))) T w) :=
  @Tristar3.MetaInst.lam_oozoyxxczcyxc Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.lam_oyxyc (w : Word) :
    K (tri (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri F T F) w) (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T w) :=
  @Tristar3.MetaInst.lam_oyxyc Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.lam_ozoyxyczc (w : Word) :
    K (tri (tri (tri B (tri B B B) B) (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri B (tri B B B) B)) (tri B (tri F T F) B) w) (tri (tri (tri T (tri T T T) T) T (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T (tri T (tri T T T) T))) T w) :=
  @Tristar3.MetaInst.lam_ozoyxyczc Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem MetaInst.lam_ozoyxxczc (w : Word) :
    K (tri (tri (tri B (tri B B B) B) (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri B (tri B B B) B)) (tri B (tri T T F) B) w) (tri (tri (tri T (tri T T T) T) T (tri (tri (tri T (tri T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T (tri T (tri T T T) T))) T w) :=
  @Tristar3.MetaInst.lam_ozoyxxczc Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

end

end Restated
end Tristar3
