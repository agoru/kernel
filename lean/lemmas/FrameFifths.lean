module

prelude
public import Any3
public import SpineSix
public import SpinePow
public import SixSpine

/-! The kernel's theorems at the frame of the fifth powers of the letters. The six lines there, each the cube clause
at the frame's word of its pivot, are the general lemma `Spine.Pow.clause5` at two lines of the letters. The other
names are the general lemmas of `SixSpine` read at the frame. -/

set_option linter.defProp false
set_option linter.unusedVariables false

@[expose] public noncomputable section

namespace Tristar3
namespace Spine
namespace FrameFifths

section TriStar
variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
variable (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
  (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
  (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
  (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
  (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
  (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
variable (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))

include carry pullF pullB eBTF eFTB meet nest in
/-- the line `BTF` at the frame of the fifth powers: `Spine.Pow.clause5` from the lines `BTF` and `FTB` -/
theorem cBTF : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :=
  (Spine.Pow.clause5 carry pullF pullB meet nest (Spine.Six.clause2 carry pullF pullB meet nest (Base6.exch_of carry
    pullF pullB meet nest eBTF) T) (Spine.Six.clause2 carry pullF pullB meet nest (Base6.exch_of carry pullF pullB
    meet nest eFTB) T) (tri T T (tri T T T)))

include carry pullF pullB eBTF eFTB meet nest in
/-- the line `FTB` at the frame of the fifth powers: `Spine.Pow.clause5` from the lines `BTF` and `FTB` -/
theorem cFTB : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :=
  (Spine.Pow.clause5 carry pullF pullB meet nest (Spine.Six.clause2 carry pullF pullB meet nest (Base6.exch_of carry
    pullF pullB meet nest eFTB) T) (Spine.Six.clause2 carry pullF pullB meet nest (Base6.exch_of carry pullF pullB
    meet nest eBTF) T) (tri T T (tri T T T)))

include carry pullF pullB eTBF eFBT meet nest in
/-- the line `TBF` at the frame of the fifth powers: `Spine.Pow.clause5` from the lines `TBF` and `FBT` -/
theorem cTBF : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :=
  (Spine.Pow.clause5 carry pullF pullB meet nest (Spine.Six.clause2 carry pullF pullB meet nest (Base6.exch_of carry
    pullF pullB meet nest eTBF) B) (Spine.Six.clause2 carry pullF pullB meet nest (Base6.exch_of carry pullF pullB
    meet nest eFBT) B) (tri B B (tri B B B)))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- the line `TFB` at the frame of the fifth powers: `Spine.Pow.clause5` from the two lines at the pivot `F`, `TFB`
and `BFT`, read off `BTF`, `FTB` and `TBF` (`Any3`) -/
theorem cTFB : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :=
  (Spine.Pow.clause5 carry pullF pullB meet nest (Spine.Six.clause2 carry pullF pullB meet nest (Base6.exch_of carry
    pullF pullB meet nest (RG.Any3.of_BTF_FTB_TBF_TFB carry pullF pullB meet nest eBTF eFTB eTBF)) F)
    (Spine.Six.clause2 carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest
    (RG.Any3.of_FTB_TBF_TFB_BFT carry pullF pullB meet nest eFTB eTBF (RG.Any3.of_BTF_FTB_TBF_TFB carry pullF pullB
    meet nest eBTF eFTB eTBF))) F) (tri F F (tri F F F)))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- the line `BFT` at the frame of the fifth powers: `Spine.Pow.clause5` from the two lines at the pivot `F`, `TFB`
and `BFT`, read off `BTF`, `FTB` and `TBF` (`Any3`) -/
theorem cBFT : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :=
  (Spine.Pow.clause5 carry pullF pullB meet nest (Spine.Six.clause2 carry pullF pullB meet nest (Base6.exch_of carry
    pullF pullB meet nest (RG.Any3.of_FTB_TBF_TFB_BFT carry pullF pullB meet nest eFTB eTBF
    (RG.Any3.of_BTF_FTB_TBF_TFB carry pullF pullB meet nest eBTF eFTB eTBF))) F) (Spine.Six.clause2 carry pullF pullB
    meet nest (Base6.exch_of carry pullF pullB meet nest (RG.Any3.of_BTF_FTB_TBF_TFB carry pullF pullB meet nest eBTF
    eFTB eTBF)) F) (tri F F (tri F F F)))

include carry pullF pullB eTBF eFBT meet nest in
/-- the line `FBT` at the frame of the fifth powers: `Spine.Pow.clause5` from the lines `TBF` and `FBT` -/
theorem cFBT : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :=
  (Spine.Pow.clause5 carry pullF pullB meet nest (Spine.Six.clause2 carry pullF pullB meet nest (Base6.exch_of carry
    pullF pullB meet nest eFBT) B) (Spine.Six.clause2 carry pullF pullB meet nest (Base6.exch_of carry pullF pullB
    meet nest eTBF) B) (tri B B (tri B B B)))

def tie_push := @Kernel.tie_push Word tri (tri T T (tri T T T)) K carry pullF pullB meet nest
def tie_trans := @Kernel.tie_trans Word tri (tri T T (tri T T T)) K carry pullF pullB meet nest
def tie_back := @Kernel.tie_back Word tri (tri T T (tri T T T)) K carry pullF pullB meet nest
def mq_pbB_X := @Kernel.mq_pbB_X Word tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)) K carry pullF pullB (cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest
def mq_pbB_Y := @Kernel.mq_pbB_Y Word tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)) K carry pullF pullB (cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) meet nest
def mq_pbB_Z := @Kernel.mq_pbB_Z Word tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)) K carry pullF pullB (cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) meet nest
def mq_pbF_X := @Kernel.mq_pbF_X Word tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)) K carry pullF pullB (cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest
def mq_pbF_Y := @Kernel.mq_pbF_Y Word tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)) K carry pullF pullB (cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest) meet nest
def mq_pbF_Z := @Kernel.mq_pbF_Z Word tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)) K carry pullF pullB (cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) meet nest
def pbB3_x := @Kernel.pbB3_x Word tri (tri T T (tri T T T)) K carry pullF pullB meet nest
def pbB3_y := @Kernel.pbB3_y Word tri (tri F F (tri F F F)) (tri T T (tri T T T)) K carry pullF pullB meet nest
def pbB3_z := @Kernel.pbB3_z Word tri (tri B B (tri B B B)) (tri T T (tri T T T)) K carry pullF pullB meet nest
def pbB5_x := @Kernel.pbB5_x Word tri (tri T T (tri T T T)) K carry pullF pullB meet nest
def pbB5_y := @Kernel.pbB5_y Word tri (tri F F (tri F F F)) (tri T T (tri T T T)) K carry pullF pullB meet nest
def pbB5_z := @Kernel.pbB5_z Word tri (tri B B (tri B B B)) (tri T T (tri T T T)) K carry pullF pullB meet nest
def pbF3_x := @Kernel.pbF3_x Word tri (tri T T (tri T T T)) K carry pullF pullB meet nest
def pbF3_y := @Kernel.pbF3_y Word tri (tri F F (tri F F F)) (tri T T (tri T T T)) K carry pullF pullB meet nest
def pbF3_z := @Kernel.pbF3_z Word tri (tri B B (tri B B B)) (tri T T (tri T T T)) K carry pullF pullB meet nest
def pbF5_x := @Kernel.pbF5_x Word tri (tri T T (tri T T T)) K carry pullF pullB meet nest
def pbF5_y := @Kernel.pbF5_y Word tri (tri F F (tri F F F)) (tri T T (tri T T T)) K carry pullF pullB meet nest
def pbF5_z := @Kernel.pbF5_z Word tri (tri B B (tri B B B)) (tri T T (tri T T T)) K carry pullF pullB meet nest

end TriStar

end FrameFifths
end Spine
end Tristar3

#print axioms Tristar3.Spine.FrameFifths.tie_push
#print axioms Tristar3.Spine.FrameFifths.tie_trans
#print axioms Tristar3.Spine.FrameFifths.tie_back
#print axioms Tristar3.Spine.FrameFifths.mq_pbB_X
#print axioms Tristar3.Spine.FrameFifths.mq_pbB_Y
#print axioms Tristar3.Spine.FrameFifths.mq_pbB_Z
#print axioms Tristar3.Spine.FrameFifths.mq_pbF_X
#print axioms Tristar3.Spine.FrameFifths.mq_pbF_Y
#print axioms Tristar3.Spine.FrameFifths.mq_pbF_Z
#print axioms Tristar3.Spine.FrameFifths.pbB3_x
#print axioms Tristar3.Spine.FrameFifths.pbB3_y
#print axioms Tristar3.Spine.FrameFifths.pbB3_z
#print axioms Tristar3.Spine.FrameFifths.pbB5_x
#print axioms Tristar3.Spine.FrameFifths.pbB5_y
#print axioms Tristar3.Spine.FrameFifths.pbB5_z
#print axioms Tristar3.Spine.FrameFifths.pbF3_x
#print axioms Tristar3.Spine.FrameFifths.pbF3_y
#print axioms Tristar3.Spine.FrameFifths.pbF3_z
#print axioms Tristar3.Spine.FrameFifths.pbF5_x
#print axioms Tristar3.Spine.FrameFifths.pbF5_y
#print axioms Tristar3.Spine.FrameFifths.pbF5_z
#print axioms Tristar3.Spine.FrameFifths.cBTF
#print axioms Tristar3.Spine.FrameFifths.cFTB
#print axioms Tristar3.Spine.FrameFifths.cTBF
#print axioms Tristar3.Spine.FrameFifths.cTFB
#print axioms Tristar3.Spine.FrameFifths.cBFT
#print axioms Tristar3.Spine.FrameFifths.cFBT
