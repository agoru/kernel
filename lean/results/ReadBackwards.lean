module

prelude
public import Base6
public import MetaInst
public import ClosingPairs
public import MirrorThree

/-! A pair of words of three letters and the pair read backwards. The heap does not separate the two words of 108 pairs;
at 18 of them the two words read backwards are the same two words, and at the 90 here they are two others.

* `turned_u_v`: the tie of the fifth powers, `s5(u) ~ s5(v)`, gives the tie of the two words read backwards. The fifth power
  of a word in front of the word read backwards is three laps (`MirrorThree.words_turned`), and one lap is the fifth power
  of a letter in front of the letter (`MetaInst`).
* `u_v_of_a_b`, where `a` and `b` are `u` and `v` read backwards: the tie of the pair read backwards gives the tie of the pair.
  The two pairs have one closing; the first gives it and it gives the second (`ClosingPairs`). Two of the 90 are in
  `ClosingSteps`: `FFF_TFB_of_FFF_BFT` and `TTB_BFF_of_FFB_BTT`. -/

@[expose] public section

namespace Tristar3
namespace ReadBackwards

section Lines
variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}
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

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxx) ~ s5(xyy)` gives `xxx ~ yyx` -/
theorem turned_TTT_TFF
    (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))
      (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri T T T) (tri F F T) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxx) ~ s5(xzz)` gives `xxx ~ zzx` -/
theorem turned_TTT_TBB
    (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))
      (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri T T T) (tri B B T) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxx) ~ s5(yxz)` gives `xxx ~ zxy` -/
theorem turned_TTT_FTB
    (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))
      (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri T T T) (tri B T F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxx) ~ s5(yyx)` gives `xxx ~ xyy` -/
theorem turned_TTT_FFT
    (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))
      (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri T T T) (tri T F F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxx) ~ s5(zxy)` gives `xxx ~ yxz` -/
theorem turned_TTT_BTF
    (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))
      (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri T T T) (tri F T B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxx) ~ s5(zzx)` gives `xxx ~ xzz` -/
theorem turned_TTT_BBT
    (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))
      (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri T T T) (tri T B B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxy) ~ s5(xyz)` gives `yxx ~ zyx` -/
theorem turned_TTF_TFB
    (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))
      (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F T T) (tri B F T) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxy) ~ s5(xzx)` gives `yxx ~ xzx` -/
theorem turned_TTF_TBT
    (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))
      (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F T T) (tri T B T) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxy) ~ s5(yyy)` gives `yxx ~ yyy` -/
theorem turned_TTF_FFF
    (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))
      (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F T T) (tri F F F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxy) ~ s5(yzz)` gives `yxx ~ zzy` -/
theorem turned_TTF_FBB
    (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))
      (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F T T) (tri B B F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxy) ~ s5(zxz)` gives `yxx ~ zxz` -/
theorem turned_TTF_BTB
    (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))
      (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F T T) (tri B T B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxy) ~ s5(zyx)` gives `yxx ~ xyz` -/
theorem turned_TTF_BFT
    (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))
      (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F T T) (tri T F B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxy) ~ s5(zzy)` gives `yxx ~ yzz` -/
theorem turned_TTF_BBF
    (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))
      (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F T T) (tri F B B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxz) ~ s5(xyx)` gives `zxx ~ xyx` -/
theorem turned_TTB_TFT
    (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))
      (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri B T T) (tri T F T) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxz) ~ s5(xzy)` gives `zxx ~ yzx` -/
theorem turned_TTB_TBF
    (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))
      (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri B T T) (tri F B T) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxz) ~ s5(yxy)` gives `zxx ~ yxy` -/
theorem turned_TTB_FTF
    (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))
      (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri B T T) (tri F T F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxz) ~ s5(yyz)` gives `zxx ~ zyy` -/
theorem turned_TTB_FFB
    (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))
      (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri B T T) (tri B F F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxz) ~ s5(yzx)` gives `zxx ~ xzy` -/
theorem turned_TTB_FBT
    (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))
      (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri B T T) (tri T B F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxz) ~ s5(zyy)` gives `zxx ~ yyz` -/
theorem turned_TTB_BFF
    (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))
      (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri B T T) (tri F F B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxz) ~ s5(zzz)` gives `zxx ~ zzz` -/
theorem turned_TTB_BBB
    (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))
      (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri B T T) (tri B B B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyx) ~ s5(xzy)` gives `xyx ~ yzx` -/
theorem turned_TFT_TBF
    (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))
      (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri T F T) (tri F B T) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyx) ~ s5(yyz)` gives `xyx ~ zyy` -/
theorem turned_TFT_FFB
    (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))
      (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri T F T) (tri B F F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyx) ~ s5(yzx)` gives `xyx ~ xzy` -/
theorem turned_TFT_FBT
    (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))
      (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri T F T) (tri T B F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyx) ~ s5(zxx)` gives `xyx ~ xxz` -/
theorem turned_TFT_BTT
    (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))
      (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri T F T) (tri T T B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyx) ~ s5(zyy)` gives `xyx ~ yyz` -/
theorem turned_TFT_BFF
    (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))
      (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri T F T) (tri F F B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyy) ~ s5(xzz)` gives `yyx ~ zzx` -/
theorem turned_TFF_TBB
    (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))
      (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F F T) (tri B B T) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyy) ~ s5(yxz)` gives `yyx ~ zxy` -/
theorem turned_TFF_FTB
    (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))
      (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F F T) (tri B T F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyy) ~ s5(yzy)` gives `yyx ~ yzy` -/
theorem turned_TFF_FBF
    (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))
      (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F F T) (tri F B F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyy) ~ s5(zxy)` gives `yyx ~ yxz` -/
theorem turned_TFF_BTF
    (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))
      (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F F T) (tri F T B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyy) ~ s5(zyz)` gives `yyx ~ zyz` -/
theorem turned_TFF_BFB
    (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))
      (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F F T) (tri B F B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyy) ~ s5(zzx)` gives `yyx ~ xzz` -/
theorem turned_TFF_BBT
    (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))
      (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F F T) (tri T B B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyz) ~ s5(xzx)` gives `zyx ~ xzx` -/
theorem turned_TFB_TBT
    (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))
      (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri B F T) (tri T B T) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyz) ~ s5(yxx)` gives `zyx ~ xxy` -/
theorem turned_TFB_FTT
    (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))
      (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri B F T) (tri T T F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyz) ~ s5(yyy)` gives `zyx ~ yyy` -/
theorem turned_TFB_FFF
    (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))
      (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri B F T) (tri F F F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyz) ~ s5(yzz)` gives `zyx ~ zzy` -/
theorem turned_TFB_FBB
    (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))
      (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri B F T) (tri B B F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyz) ~ s5(zxz)` gives `zyx ~ zxz` -/
theorem turned_TFB_BTB
    (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))
      (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri B F T) (tri B T B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyz) ~ s5(zzy)` gives `zyx ~ yzz` -/
theorem turned_TFB_BBF
    (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))
      (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri B F T) (tri F B B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzx) ~ s5(yxx)` gives `xzx ~ xxy` -/
theorem turned_TBT_FTT
    (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))
      (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri T B T) (tri T T F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzx) ~ s5(yzz)` gives `xzx ~ zzy` -/
theorem turned_TBT_FBB
    (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))
      (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri T B T) (tri B B F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzx) ~ s5(zyx)` gives `xzx ~ xyz` -/
theorem turned_TBT_BFT
    (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))
      (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri T B T) (tri T F B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzx) ~ s5(zzy)` gives `xzx ~ yzz` -/
theorem turned_TBT_BBF
    (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))
      (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri T B T) (tri F B B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzy) ~ s5(yxy)` gives `yzx ~ yxy` -/
theorem turned_TBF_FTF
    (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))
      (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F B T) (tri F T F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzy) ~ s5(yyz)` gives `yzx ~ zyy` -/
theorem turned_TBF_FFB
    (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))
      (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F B T) (tri B F F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzy) ~ s5(zxx)` gives `yzx ~ xxz` -/
theorem turned_TBF_BTT
    (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))
      (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F B T) (tri T T B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzy) ~ s5(zyy)` gives `yzx ~ yyz` -/
theorem turned_TBF_BFF
    (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))
      (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F B T) (tri F F B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzy) ~ s5(zzz)` gives `yzx ~ zzz` -/
theorem turned_TBF_BBB
    (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))
      (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F B T) (tri B B B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzz) ~ s5(yxz)` gives `zzx ~ zxy` -/
theorem turned_TBB_FTB
    (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))
      (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri B B T) (tri B T F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzz) ~ s5(yyx)` gives `zzx ~ xyy` -/
theorem turned_TBB_FFT
    (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))
      (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri B B T) (tri T F F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzz) ~ s5(yzy)` gives `zzx ~ yzy` -/
theorem turned_TBB_FBF
    (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))
      (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri B B T) (tri F B F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzz) ~ s5(zxy)` gives `zzx ~ yxz` -/
theorem turned_TBB_BTF
    (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))
      (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri B B T) (tri F T B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzz) ~ s5(zyz)` gives `zzx ~ zyz` -/
theorem turned_TBB_BFB
    (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))
      (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri B B T) (tri B F B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(yyy)` gives `xxy ~ yyy` -/
theorem turned_FTT_FFF
    (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T))
      (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri T T F) (tri F F F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(yzz)` gives `xxy ~ zzy` -/
theorem turned_FTT_FBB
    (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T))
      (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri T T F) (tri B B F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(zxz)` gives `xxy ~ zxz` -/
theorem turned_FTT_BTB
    (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T))
      (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri T T F) (tri B T B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(zyx)` gives `xxy ~ xyz` -/
theorem turned_FTT_BFT
    (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T))
      (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri T T F) (tri T F B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(zzy)` gives `xxy ~ yzz` -/
theorem turned_FTT_BBF
    (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T))
      (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri T T F) (tri F B B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(yyz)` gives `yxy ~ zyy` -/
theorem turned_FTF_FFB
    (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F))
      (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F T F) (tri B F F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(yzx)` gives `yxy ~ xzy` -/
theorem turned_FTF_FBT
    (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F))
      (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F T F) (tri T B F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(zxx)` gives `yxy ~ xxz` -/
theorem turned_FTF_BTT
    (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F))
      (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F T F) (tri T T B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(zyy)` gives `yxy ~ yyz` -/
theorem turned_FTF_BFF
    (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F))
      (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F T F) (tri F F B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(yyx)` gives `zxy ~ xyy` -/
theorem turned_FTB_FFT
    (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B))
      (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri B T F) (tri T F F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(yzy)` gives `zxy ~ yzy` -/
theorem turned_FTB_FBF
    (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B))
      (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri B T F) (tri F B F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(zyz)` gives `zxy ~ zyz` -/
theorem turned_FTB_BFB
    (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B))
      (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri B T F) (tri B F B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(zzx)` gives `zxy ~ xzz` -/
theorem turned_FTB_BBT
    (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B))
      (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri B T F) (tri T B B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(yzy)` gives `xyy ~ yzy` -/
theorem turned_FFT_FBF
    (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T))
      (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri T F F) (tri F B F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(zxy)` gives `xyy ~ yxz` -/
theorem turned_FFT_BTF
    (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T))
      (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri T F F) (tri F T B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(zyz)` gives `xyy ~ zyz` -/
theorem turned_FFT_BFB
    (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T))
      (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri T F F) (tri B F B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(zzx)` gives `xyy ~ xzz` -/
theorem turned_FFT_BBT
    (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T))
      (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri T F F) (tri T B B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(yzz)` gives `yyy ~ zzy` -/
theorem turned_FFF_FBB
    (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F))
      (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F F F) (tri B B F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(zyx)` gives `yyy ~ xyz` -/
theorem turned_FFF_BFT
    (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F))
      (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F F F) (tri T F B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(zzy)` gives `yyy ~ yzz` -/
theorem turned_FFF_BBF
    (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F))
      (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F F F) (tri F B B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(yzx)` gives `zyy ~ xzy` -/
theorem turned_FFB_FBT
    (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B))
      (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri B F F) (tri T B F) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(zxx)` gives `zyy ~ xxz` -/
theorem turned_FFB_BTT
    (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B))
      (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri B F F) (tri T T B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(zzz)` gives `zyy ~ zzz` -/
theorem turned_FFB_BBB
    (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B))
      (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri B F F) (tri B B B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(zxx)` gives `xzy ~ xxz` -/
theorem turned_FBT_BTT
    (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T))
      (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri T B F) (tri T T B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(zyy)` gives `xzy ~ yyz` -/
theorem turned_FBT_BFF
    (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T))
      (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri T B F) (tri F F B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(zzz)` gives `xzy ~ zzz` -/
theorem turned_FBT_BBB
    (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T))
      (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri T B F) (tri B B B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(zxy)` gives `yzy ~ yxz` -/
theorem turned_FBF_BTF
    (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F))
      (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F B F) (tri F T B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(zzx)` gives `yzy ~ xzz` -/
theorem turned_FBF_BBT
    (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F))
      (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F B F) (tri T B B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(zxz)` gives `zzy ~ zxz` -/
theorem turned_FBB_BTB
    (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B))
      (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri B B F) (tri B T B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(zyx)` gives `zzy ~ xyz` -/
theorem turned_FBB_BFT
    (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B))
      (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri B B F) (tri T F B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxx) ~ s5(zyy)` gives `xxz ~ yyz` -/
theorem turned_BTT_BFF
    (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))
      (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri T T B) (tri F F B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxx) ~ s5(zzz)` gives `xxz ~ zzz` -/
theorem turned_BTT_BBB
    (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))
      (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri T T B) (tri B B B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxy) ~ s5(zyz)` gives `yxz ~ zyz` -/
theorem turned_BTF_BFB
    (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))
      (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F T B) (tri B F B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxy) ~ s5(zzx)` gives `yxz ~ xzz` -/
theorem turned_BTF_BBT
    (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))
      (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F T B) (tri T B B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxz) ~ s5(zyx)` gives `zxz ~ xyz` -/
theorem turned_BTB_BFT
    (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))
      (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri B T B) (tri T F B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxz) ~ s5(zzy)` gives `zxz ~ yzz` -/
theorem turned_BTB_BBF
    (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))
      (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri B T B) (tri F B B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyx) ~ s5(zzy)` gives `xyz ~ yzz` -/
theorem turned_BFT_BBF
    (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T))
      (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri T F B) (tri F B B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyy) ~ s5(zzz)` gives `yyz ~ zzz` -/
theorem turned_BFF_BBB
    (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F))
      (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F F B) (tri B B B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyz) ~ s5(zzx)` gives `zyz ~ xzz` -/
theorem turned_BFB_BBT
    (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B))
      (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri B F B) (tri T B B) :=
  (MirrorThree.words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F)
    (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)

include carry pullF pullB eTFB eBFT meet nest in
/-- `xxx ~ yyx` gives `xxx ~ xyy`, through the squares of two letters, which pass each other -/
theorem TTT_TFF_of_TTT_FFT (h : K (tri T T T) (tri F F T)) : K (tri T T T) (tri T F F) :=
  (Base6.symm meet nest pullF (ClosingPairs.TFF_TTT_of_squares carry pullF pullB eTFB meet nest
    (ClosingPairs.squares_of_FFT_TTT carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF h) T)))

include carry pullF pullB eTBF eFBT meet nest in
/-- `xxx ~ zzx` gives `xxx ~ xzz`, through the squares of two letters, which pass each other -/
theorem TTT_TBB_of_TTT_BBT (h : K (tri T T T) (tri B B T)) : K (tri T T T) (tri T B B) :=
  (Base6.symm meet nest pullF (ClosingPairs.TBB_TTT_of_squares carry pullF pullB eTBF meet nest
    (ClosingPairs.squares_of_BBT_TTT carry pullF pullB eFBT meet nest (Base6.symm meet nest pullF h) T)))

include carry pullF pullB eBTF eFTB eTFB eFBT meet nest in
/-- `xxx ~ zxy` gives `xxx ~ yxz`, through the squares of two letters, which pass each other -/
theorem TTT_FTB_of_TTT_BTF (h : K (tri T T T) (tri B T F)) : K (tri T T T) (tri F T B) :=
  (Base6.symm meet nest pullF (ClosingPairs.FTB_TTT_of_squares carry pullF pullB eFTB eTFB meet nest
    (ClosingPairs.squares_of_BTF_TTT carry pullF pullB eBTF eFBT meet nest (Base6.symm meet nest pullF h) T)))

include carry pullF pullB eTFB eBFT meet nest in
/-- `xxx ~ xyy` gives `xxx ~ yyx`, through the squares of two letters, which pass each other -/
theorem TTT_FFT_of_TTT_TFF (h : K (tri T T T) (tri T F F)) : K (tri T T T) (tri F F T) :=
  (Base6.symm meet nest pullF (ClosingPairs.FFT_TTT_of_squares carry pullF pullB eTFB meet nest
    (ClosingPairs.squares_of_TFF_TTT carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF h) T)))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xxx ~ yxz` gives `xxx ~ zxy`, through the squares of two letters, which pass each other -/
theorem TTT_BTF_of_TTT_FTB (h : K (tri T T T) (tri F T B)) : K (tri T T T) (tri B T F) :=
  (Base6.symm meet nest pullF (ClosingPairs.BTF_TTT_of_squares carry pullF pullB eBTF eTBF meet nest
    (ClosingPairs.squares_of_FTB_TTT carry pullF pullB eFTB eBFT meet nest (Base6.symm meet nest pullF h) T)))

include carry pullF pullB eTBF eFBT meet nest in
/-- `xxx ~ xzz` gives `xxx ~ zzx`, through the squares of two letters, which pass each other -/
theorem TTT_BBT_of_TTT_TBB (h : K (tri T T T) (tri T B B)) : K (tri T T T) (tri B B T) :=
  (Base6.symm meet nest pullF (ClosingPairs.BBT_TTT_of_squares carry pullF pullB eTBF meet nest
    (ClosingPairs.squares_of_TBB_TTT carry pullF pullB eFBT meet nest (Base6.symm meet nest pullF h) T)))

include carry pullF pullB eFTB eTFB eBFT eTBF meet nest in
/-- `yxx ~ zyx` gives `xxy ~ xyz`, through the squares of two letters, which pass each other -/
theorem TTF_TFB_of_FTT_BFT (h : K (tri F T T) (tri B F T)) : K (tri T T F) (tri T F B) :=
  (Base6.symm meet nest pullF (ClosingPairs.TFB_TTF_of_squares carry pullF pullB eTFB meet nest
    (ClosingPairs.squares_of_FTT_BFT carry pullF pullB eFTB eBFT eTBF meet nest h T)))

include carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest in
/-- `yxx ~ xzx` gives `xxy ~ xzx`, through the squares of two letters, which pass each other -/
theorem TTF_TBT_of_FTT_TBT (h : K (tri F T T) (tri T B T)) : K (tri T T F) (tri T B T) :=
  (Base6.symm meet nest pullF (ClosingPairs.TBT_TTF_of_squares carry pullF pullB eBTF eTFB meet nest
    (ClosingPairs.squares_of_FTT_TBT carry pullF pullB eBFT eTBF eFBT meet nest h T)))

include carry pullF pullB eTFB eBFT meet nest in
/-- `yxx ~ yyy` gives `xxy ~ yyy`, through the squares of two letters, which pass each other -/
theorem TTF_FFF_of_FTT_FFF (h : K (tri F T T) (tri F F F)) : K (tri T T F) (tri F F F) :=
  (Base6.symm meet nest pullF (ClosingPairs.FFF_TTF_of_squares carry pullF pullB eTFB meet nest
    (ClosingPairs.squares_of_FFF_FTT carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF h) T)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yxx ~ zzy` gives `xxy ~ yzz`, through `yzy ~ zyz` -/
theorem TTF_FBB_of_FTT_BBF (h : K (tri F T T) (tri B B F)) : K (tri T T F) (tri F B B) :=
  (Base6.symm meet nest pullF (ClosingPairs.FBB_TTF_of_braid carry pullF pullB eBTF eFTB eTFB eBFT meet nest
    (ClosingPairs.braid_of_FTT_BBF carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yxx ~ zxz` gives `xxy ~ zxz`, through the squares of two letters, which pass each other -/
theorem TTF_BTB_of_FTT_BTB (h : K (tri F T T) (tri B T B)) : K (tri T T F) (tri B T B) :=
  (Base6.symm meet nest pullF (ClosingPairs.BTB_TTF_of_squares carry pullF pullB eBTF eTFB eTBF meet nest
    (ClosingPairs.squares_of_FTT_BTB carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h T)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yxx ~ xyz` gives `xxy ~ zyx`, through `yyy ~ xzx` -/
theorem TTF_BFT_of_FTT_TFB (h : K (tri F T T) (tri T F B)) : K (tri T T F) (tri B F T) :=
  (Base6.symm meet nest pullF (ClosingPairs.BFT_TTF_of_cube carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest
    (ClosingPairs.cube_of_FTT_TFB carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h)))

include carry pullF pullB eTBF eFBT meet nest in
/-- `yxx ~ yzz` gives `xxy ~ zzy`, through the squares of two letters, which pass each other -/
theorem TTF_BBF_of_FTT_FBB (h : K (tri F T T) (tri F B B)) : K (tri T T F) (tri B B F) :=
  (Base6.symm meet nest pullF (ClosingPairs.BBF_TTF_of_squares carry pullF pullB eTBF meet nest
    (ClosingPairs.squares_of_FBB_FTT carry pullF pullB eFBT meet nest (Base6.symm meet nest pullF h) T)))

include carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `zxx ~ xyx` gives `xxz ~ xyx`, through the squares of two letters, which pass each other -/
theorem TTB_TFT_of_BTT_TFT (h : K (tri B T T) (tri T F T)) : K (tri T T B) (tri T F T) :=
  (Base6.symm meet nest pullF (ClosingPairs.TFT_TTB_of_squares carry pullF pullB eFTB eTBF meet nest
    (ClosingPairs.squares_of_BTT_TFT carry pullF pullB eTFB eBFT eFBT meet nest h T)))

include carry pullF pullB eBTF eTFB eTBF eFBT meet nest in
/-- `zxx ~ yzx` gives `xxz ~ xzy`, through the squares of two letters, which pass each other -/
theorem TTB_TBF_of_BTT_FBT (h : K (tri B T T) (tri F B T)) : K (tri T T B) (tri T B F) :=
  (Base6.symm meet nest pullF (ClosingPairs.TBF_TTB_of_squares carry pullF pullB eTBF meet nest
    (ClosingPairs.squares_of_FBT_BTT carry pullF pullB eBTF eTFB eFBT meet nest (Base6.symm meet nest pullF h) T)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `zxx ~ yxy` gives `xxz ~ yxy`, through the squares of two letters, which pass each other -/
theorem TTB_FTF_of_BTT_FTF (h : K (tri B T T) (tri F T F)) : K (tri T T B) (tri F T F) :=
  (Base6.symm meet nest pullF (ClosingPairs.FTF_TTB_of_squares carry pullF pullB eFTB eTFB eTBF meet nest
    (ClosingPairs.squares_of_FTF_BTT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest
    pullF h) T)))

include carry pullF pullB eTFB eBFT meet nest in
/-- `zxx ~ zyy` gives `xxz ~ yyz`, through the squares of two letters, which pass each other -/
theorem TTB_FFB_of_BTT_BFF (h : K (tri B T T) (tri B F F)) : K (tri T T B) (tri F F B) :=
  (Base6.symm meet nest pullF (ClosingPairs.FFB_TTB_of_squares carry pullF pullB eTFB meet nest
    (ClosingPairs.squares_of_BFF_BTT carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF h) T)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `zxx ~ xzy` gives `xxz ~ yzx`, through `yyy ~ xzx` -/
theorem TTB_FBT_of_BTT_TBF (h : K (tri B T T) (tri T B F)) : K (tri T T B) (tri F B T) :=
  (Base6.symm meet nest pullF (ClosingPairs.FBT_TTB_of_cube carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest
    (ClosingPairs.cube_of_BTT_TBF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h)))

include carry pullF pullB eTBF eFBT meet nest in
/-- `zxx ~ zzz` gives `xxz ~ zzz`, through the squares of two letters, which pass each other -/
theorem TTB_BBB_of_BTT_BBB (h : K (tri B T T) (tri B B B)) : K (tri T T B) (tri B B B) :=
  (Base6.symm meet nest pullF (ClosingPairs.BBB_TTB_of_squares carry pullF pullB eTBF meet nest
    (ClosingPairs.squares_of_BBB_BTT carry pullF pullB eFBT meet nest (Base6.symm meet nest pullF h) T)))

include carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest in
/-- `xyx ~ yzx` gives `xyx ~ xzy`, through the squares of two letters, which pass each other -/
theorem TFT_TBF_of_TFT_FBT (h : K (tri T F T) (tri F B T)) : K (tri T F T) (tri T B F) :=
  (ClosingPairs.TFT_TBF_of_squares carry pullF pullB eBTF eTFB eBFT meet nest (ClosingPairs.squares_of_FBT_TFT carry
    pullF pullB eBTF eFTB eBFT eFBT meet nest (Base6.symm meet nest pullF h) T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `xyx ~ zyy` gives `xyx ~ yyz`, through the squares of two letters, which pass each other -/
theorem TFT_FFB_of_TFT_BFF (h : K (tri T F T) (tri B F F)) : K (tri T F T) (tri F F B) :=
  (Base6.symm meet nest pullF (ClosingPairs.FFB_TFT_of_squares carry pullF pullB eFTB eTFB meet nest
    (ClosingPairs.squares_of_BFF_TFT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest
    pullF h) T)))

include carry pullF pullB eFTB eTFB eBFT eTBF meet nest in
/-- `xyx ~ xzy` gives `xyx ~ yzx`, through the squares of two letters, which pass each other -/
theorem TFT_FBT_of_TFT_TBF (h : K (tri T F T) (tri T B F)) : K (tri T F T) (tri F B T) :=
  (Base6.symm meet nest pullF (ClosingPairs.FBT_TFT_of_squares carry pullF pullB eTFB meet nest
    (ClosingPairs.squares_of_TFT_TBF carry pullF pullB eFTB eBFT eTBF meet nest h T)))

include carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest in
/-- `xyx ~ xxz` gives `xyx ~ zxx`, through the squares of two letters, which pass each other -/
theorem TFT_BTT_of_TFT_TTB (h : K (tri T F T) (tri T T B)) : K (tri T F T) (tri B T T) :=
  (Base6.symm meet nest pullF (ClosingPairs.BTT_TFT_of_squares carry pullF pullB eBTF eTFB meet nest
    (ClosingPairs.squares_of_TFT_TTB carry pullF pullB eBFT eTBF eFBT meet nest h T)))

include carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest in
/-- `xyx ~ yyz` gives `xyx ~ zyy`, through the squares of two letters, which pass each other -/
theorem TFT_BFF_of_TFT_FFB (h : K (tri T F T) (tri F F B)) : K (tri T F T) (tri B F F) :=
  (Base6.symm meet nest pullF (ClosingPairs.BFF_TFT_of_squares carry pullF pullB eBTF eTFB meet nest
    (ClosingPairs.squares_of_FFB_TFT carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest (Base6.symm meet nest pullF
    h) T)))

include carry pullF pullB eTFB eBFT meet nest in
/-- `yyx ~ zzx` gives `xyy ~ xzz`, through the squares of two letters, which pass each other -/
theorem TFF_TBB_of_FFT_BBT (h : K (tri F F T) (tri B B T)) : K (tri T F F) (tri T B B) :=
  (ClosingPairs.TFF_TBB_of_squares carry pullF pullB eTFB eBFT meet nest (ClosingPairs.squares_of_FFT_BBT carry pullF
    pullB eTFB eBFT meet nest h T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yyx ~ zxy` gives `xyy ~ yxz`, through `yyy ~ xzx` -/
theorem TFF_FTB_of_FFT_BTF (h : K (tri F F T) (tri B T F)) : K (tri T F F) (tri F T B) :=
  (Base6.symm meet nest pullF (ClosingPairs.FTB_TFF_of_cube carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    (ClosingPairs.cube_of_FFT_BTF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h)))

include carry pullF pullB eFTB eTFB eBFT eTBF meet nest in
/-- `yyx ~ yzy` gives `xyy ~ yzy`, through the squares of two letters, which pass each other -/
theorem TFF_FBF_of_FFT_FBF (h : K (tri F F T) (tri F B F)) : K (tri T F F) (tri F B F) :=
  (Base6.symm meet nest pullF (ClosingPairs.FBF_TFF_of_squares carry pullF pullB eTFB meet nest
    (ClosingPairs.squares_of_FFT_FBF carry pullF pullB eFTB eBFT eTBF meet nest h T)))

include carry pullF pullB eBTF eTFB eBFT eTBF meet nest in
/-- `yyx ~ yxz` gives `xyy ~ zxy`, through the squares of two letters, which pass each other -/
theorem TFF_BTF_of_FFT_FTB (h : K (tri F F T) (tri F T B)) : K (tri T F F) (tri B T F) :=
  (Base6.symm meet nest pullF (ClosingPairs.BTF_TFF_of_squares carry pullF pullB eBTF eTFB meet nest
    (ClosingPairs.squares_of_FFT_FTB carry pullF pullB eTFB eBFT eTBF meet nest h T)))

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yyx ~ zyz` gives `xyy ~ zyz`, through the squares of two letters, which pass each other -/
theorem TFF_BFB_of_FFT_BFB (h : K (tri F F T) (tri B F B)) : K (tri T F F) (tri B F B) :=
  (Base6.symm meet nest pullF (ClosingPairs.BFB_TFF_of_squares carry pullF pullB eTBF meet nest
    (ClosingPairs.squares_of_FFT_BFB carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest h T)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yyx ~ xzz` gives `xyy ~ zzx`, through `yzy ~ zyz` -/
theorem TFF_BBT_of_FFT_TBB (h : K (tri F F T) (tri T B B)) : K (tri T F F) (tri B B T) :=
  (Base6.symm meet nest pullF (ClosingPairs.BBT_TFF_of_braid carry pullF pullB eBTF eFTB eTBF eFBT meet nest
    (ClosingPairs.braid_of_FFT_TBB carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest h)))

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `zyx ~ xzx` gives `xyz ~ xzx`, through the squares of two letters, which pass each other -/
theorem TFB_TBT_of_BFT_TBT (h : K (tri B F T) (tri T B T)) : K (tri T F B) (tri T B T) :=
  (ClosingPairs.TFB_TBT_of_squares carry pullF pullB eFTB eTBF eFBT meet nest (ClosingPairs.squares_of_BFT_TBT carry
    pullF pullB eBTF eFTB eBFT eFBT meet nest h T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `zyx ~ xxy` gives `xyz ~ yxx`, through `yyy ~ xzx` -/
theorem TFB_FTT_of_BFT_TTF (h : K (tri B F T) (tri T T F)) : K (tri T F B) (tri F T T) :=
  (Base6.symm meet nest pullF (ClosingPairs.FTT_TFB_of_cube carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest
    (ClosingPairs.cube_of_BFT_TTF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h)))

include carry pullF pullB eFTB eTFB eTBF eFBT meet nest in
/-- `zyx ~ zzy` gives `xyz ~ yzz`, through the squares of two letters, which pass each other -/
theorem TFB_FBB_of_BFT_BBF (h : K (tri B F T) (tri B B F)) : K (tri T F B) (tri F B B) :=
  (Base6.symm meet nest pullF (ClosingPairs.FBB_TFB_of_squares carry pullF pullB eTFB meet nest
    (ClosingPairs.squares_of_BFT_BBF carry pullF pullB eFTB eTBF eFBT meet nest h T)))

include carry pullF pullB eBTF eBFT eTBF eFBT meet nest in
/-- `zyx ~ zxz` gives `xyz ~ zxz`, through the squares of two letters, which pass each other -/
theorem TFB_BTB_of_BFT_BTB (h : K (tri B F T) (tri B T B)) : K (tri T F B) (tri B T B) :=
  (Base6.symm meet nest pullF (ClosingPairs.BTB_TFB_of_squares carry pullF pullB eBTF eTBF meet nest
    (ClosingPairs.squares_of_BFT_BTB carry pullF pullB eBFT eTBF eFBT meet nest h T)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `zyx ~ yzz` gives `xyz ~ zzy`, through `yyy ~ xzx` -/
theorem TFB_BBF_of_BFT_FBB (h : K (tri B F T) (tri F B B)) : K (tri T F B) (tri B B F) :=
  (Base6.symm meet nest pullF (ClosingPairs.BBF_TFB_of_cube carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest
    (ClosingPairs.cube_of_FBB_BFT carry pullF pullB eBTF eFTB eTBF eFBT meet nest (Base6.symm meet nest pullF h))))

include carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `xzx ~ xxy` gives `xzx ~ yxx`, through the squares of two letters, which pass each other -/
theorem TBT_FTT_of_TBT_TTF (h : K (tri T B T) (tri T T F)) : K (tri T B T) (tri F T T) :=
  (Base6.symm meet nest pullF (ClosingPairs.FTT_TBT_of_squares carry pullF pullB eFTB eTBF meet nest
    (ClosingPairs.squares_of_TBT_TTF carry pullF pullB eTFB eBFT eFBT meet nest h T)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF meet nest in
/-- `xzx ~ zzy` gives `xzx ~ yzz`, through the squares of two letters, which pass each other -/
theorem TBT_FBB_of_TBT_BBF (h : K (tri T B T) (tri B B F)) : K (tri T B T) (tri F B B) :=
  (Base6.symm meet nest pullF (ClosingPairs.FBB_TBT_of_squares carry pullF pullB eFTB eTBF meet nest
    (ClosingPairs.squares_of_BBF_TBT carry pullF pullB eBTF eFTB eTFB eBFT eTBF meet nest (Base6.symm meet nest pullF
    h) T)))

include carry pullF pullB eBTF eTFB eTBF eFBT meet nest in
/-- `xzx ~ xyz` gives `xzx ~ zyx`, through the squares of two letters, which pass each other -/
theorem TBT_BFT_of_TBT_TFB (h : K (tri T B T) (tri T F B)) : K (tri T B T) (tri B F T) :=
  (Base6.symm meet nest pullF (ClosingPairs.BFT_TBT_of_squares carry pullF pullB eTBF meet nest
    (ClosingPairs.squares_of_TFB_TBT carry pullF pullB eBTF eTFB eFBT meet nest (Base6.symm meet nest pullF h) T)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `xzx ~ yzz` gives `xzx ~ zzy`, through the squares of two letters, which pass each other -/
theorem TBT_BBF_of_TBT_FBB (h : K (tri T B T) (tri F B B)) : K (tri T B T) (tri B B F) :=
  (Base6.symm meet nest pullF (ClosingPairs.BBF_TBT_of_squares carry pullF pullB eBTF eTBF meet nest
    (ClosingPairs.squares_of_FBB_TBT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest
    pullF h) T)))

include carry pullF pullB eFTB eTFB eBFT eFBT meet nest in
/-- `yzx ~ yxy` gives `xzy ~ yxy`, through the squares of two letters, which pass each other -/
theorem TBF_FTF_of_FBT_FTF (h : K (tri F B T) (tri F T F)) : K (tri T B F) (tri F T F) :=
  (Base6.symm meet nest pullF (ClosingPairs.FTF_TBF_of_squares carry pullF pullB eFTB eTFB meet nest
    (ClosingPairs.squares_of_FBT_FTF carry pullF pullB eTFB eBFT eFBT meet nest h T)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yzx ~ zyy` gives `xzy ~ yyz`, through `yyy ~ xzx` -/
theorem TBF_FFB_of_FBT_BFF (h : K (tri F B T) (tri B F F)) : K (tri T B F) (tri F F B) :=
  (Base6.symm meet nest pullF (ClosingPairs.FFB_TBF_of_cube carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest
    (ClosingPairs.cube_of_FBT_BFF carry pullF pullB eBTF eFTB eTFB eBFT meet nest h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yzx ~ xxz` gives `xzy ~ zxx`, through `yyy ~ xzx` -/
theorem TBF_BTT_of_FBT_TTB (h : K (tri F B T) (tri T T B)) : K (tri T B F) (tri B T T) :=
  (Base6.symm meet nest pullF (ClosingPairs.BTT_TBF_of_cube carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    (ClosingPairs.cube_of_FBT_TTB carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h)))

include carry pullF pullB eBTF eTFB eBFT eTBF meet nest in
/-- `yzx ~ yyz` gives `xzy ~ zyy`, through the squares of two letters, which pass each other -/
theorem TBF_BFF_of_FBT_FFB (h : K (tri F B T) (tri F F B)) : K (tri T B F) (tri B F F) :=
  (Base6.symm meet nest pullF (ClosingPairs.BFF_TBF_of_squares carry pullF pullB eTBF meet nest
    (ClosingPairs.squares_of_FFB_FBT carry pullF pullB eBTF eTFB eBFT meet nest (Base6.symm meet nest pullF h) T)))

include carry pullF pullB eTBF eFBT meet nest in
/-- `yzx ~ zzz` gives `xzy ~ zzz`, through the squares of two letters, which pass each other -/
theorem TBF_BBB_of_FBT_BBB (h : K (tri F B T) (tri B B B)) : K (tri T B F) (tri B B B) :=
  (Base6.symm meet nest pullF (ClosingPairs.BBB_TBF_of_squares carry pullF pullB eTBF meet nest
    (ClosingPairs.squares_of_FBT_BBB carry pullF pullB eFBT meet nest h T)))

include carry pullF pullB eFTB eTFB eTBF eFBT meet nest in
/-- `zzx ~ zxy` gives `xzz ~ yxz`, through the squares of two letters, which pass each other -/
theorem TBB_FTB_of_BBT_BTF (h : K (tri B B T) (tri B T F)) : K (tri T B B) (tri F T B) :=
  (Base6.symm meet nest pullF (ClosingPairs.FTB_TBB_of_squares carry pullF pullB eFTB eTBF meet nest
    (ClosingPairs.squares_of_BBT_BTF carry pullF pullB eTFB eTBF eFBT meet nest h T)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `zzx ~ xyy` gives `xzz ~ yyx`, through `yzy ~ zyz` -/
theorem TBB_FFT_of_BBT_TFF (h : K (tri B B T) (tri T F F)) : K (tri T B B) (tri F F T) :=
  (Base6.symm meet nest pullF (ClosingPairs.FFT_TBB_of_braid carry pullF pullB eBTF eFTB eTFB eBFT meet nest
    (ClosingPairs.braid_of_BBT_TFF carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest in
/-- `zzx ~ yzy` gives `xzz ~ yzy`, through the squares of two letters, which pass each other -/
theorem TBB_FBF_of_BBT_FBF (h : K (tri B B T) (tri F B F)) : K (tri T B B) (tri F B F) :=
  (Base6.symm meet nest pullF (ClosingPairs.FBF_TBB_of_squares carry pullF pullB eTFB meet nest
    (ClosingPairs.squares_of_FBF_BBT carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest (Base6.symm meet nest pullF
    h) T)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `zzx ~ yxz` gives `xzz ~ zxy`, through `yyy ~ xzx` -/
theorem TBB_BTF_of_BBT_FTB (h : K (tri B B T) (tri F T B)) : K (tri T B B) (tri B T F) :=
  (Base6.symm meet nest pullF (ClosingPairs.BTF_TBB_of_cube carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest
    (ClosingPairs.cube_of_FTB_BBT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest
    pullF h))))

include carry pullF pullB eBTF eTFB eTBF eFBT meet nest in
/-- `zzx ~ zyz` gives `xzz ~ zyz`, through the squares of two letters, which pass each other -/
theorem TBB_BFB_of_BBT_BFB (h : K (tri B B T) (tri B F B)) : K (tri T B B) (tri B F B) :=
  (Base6.symm meet nest pullF (ClosingPairs.BFB_TBB_of_squares carry pullF pullB eTBF meet nest
    (ClosingPairs.squares_of_BFB_BBT carry pullF pullB eBTF eTFB eFBT meet nest (Base6.symm meet nest pullF h) T)))

include carry pullF pullB eTFB eBFT meet nest in
/-- `xxy ~ yyy` gives `yxx ~ yyy`, through the squares of two letters, which pass each other -/
theorem FTT_FFF_of_TTF_FFF (h : K (tri T T F) (tri F F F)) : K (tri F T T) (tri F F F) :=
  (Base6.symm meet nest pullF (ClosingPairs.FFF_FTT_of_squares carry pullF pullB eTFB meet nest
    (ClosingPairs.squares_of_FFF_TTF carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF h) T)))

include carry pullF pullB eTBF eFBT meet nest in
/-- `xxy ~ zzy` gives `yxx ~ yzz`, through the squares of two letters, which pass each other -/
theorem FTT_FBB_of_TTF_BBF (h : K (tri T T F) (tri B B F)) : K (tri F T T) (tri F B B) :=
  (Base6.symm meet nest pullF (ClosingPairs.FBB_FTT_of_squares carry pullF pullB eTBF meet nest
    (ClosingPairs.squares_of_BBF_TTF carry pullF pullB eFBT meet nest (Base6.symm meet nest pullF h) T)))

include carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest in
/-- `xxy ~ zxz` gives `yxx ~ zxz`, through the squares of two letters, which pass each other -/
theorem FTT_BTB_of_TTF_BTB (h : K (tri T T F) (tri B T B)) : K (tri F T T) (tri B T B) :=
  (ClosingPairs.FTT_BTB_of_squares carry pullF pullB eTBF eFBT meet nest (ClosingPairs.squares_of_BTB_TTF carry pullF
    pullB eBTF eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest pullF h) T))

include carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest in
/-- `xxy ~ xyz` gives `yxx ~ zyx`, through the squares of two letters, which pass each other -/
theorem FTT_BFT_of_TTF_TFB (h : K (tri T T F) (tri T F B)) : K (tri F T T) (tri B F T) :=
  (ClosingPairs.FTT_BFT_of_squares carry pullF pullB eTFB eBFT meet nest (ClosingPairs.squares_of_TFB_TTF carry pullF
    pullB eBTF eFTB eBFT eFBT meet nest (Base6.symm meet nest pullF h) T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `xxy ~ yzz` gives `yxx ~ zzy`, through `yzy ~ zyz` -/
theorem FTT_BBF_of_TTF_FBB (h : K (tri T T F) (tri F B B)) : K (tri F T T) (tri B B F) :=
  (ClosingPairs.FTT_BBF_of_braid carry pullF pullB eTFB eBFT eTBF eFBT meet nest (ClosingPairs.braid_of_FBB_TTF carry
    pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eFTB eTFB eBFT eTBF meet nest in
/-- `yxy ~ zyy` gives `yxy ~ yyz`, through the squares of two letters, which pass each other -/
theorem FTF_FFB_of_FTF_BFF (h : K (tri F T F) (tri B F F)) : K (tri F T F) (tri F F B) :=
  (Base6.symm meet nest pullF (ClosingPairs.FFB_FTF_of_squares carry pullF pullB eTFB meet nest
    (ClosingPairs.squares_of_FTF_BFF carry pullF pullB eFTB eBFT eTBF meet nest h T)))

include carry pullF pullB eBTF eTFB eBFT eTBF meet nest in
/-- `yxy ~ xzy` gives `yxy ~ yzx`, through the squares of two letters, which pass each other -/
theorem FTF_FBT_of_FTF_TBF (h : K (tri F T F) (tri T B F)) : K (tri F T F) (tri F B T) :=
  (Base6.symm meet nest pullF (ClosingPairs.FBT_FTF_of_squares carry pullF pullB eBTF eTFB eBFT meet nest
    (ClosingPairs.squares_of_FTF_TBF carry pullF pullB eTFB eBFT eTBF meet nest h T)))

include carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yxy ~ xxz` gives `yxy ~ zxx`, through the squares of two letters, which pass each other -/
theorem FTF_BTT_of_FTF_TTB (h : K (tri F T F) (tri T T B)) : K (tri F T F) (tri B T T) :=
  (ClosingPairs.FTF_BTT_of_squares carry pullF pullB eTFB eBFT meet nest (ClosingPairs.squares_of_FTF_TTB carry pullF
    pullB eFTB eTFB eBFT eTBF eFBT meet nest h T))

include carry pullF pullB eBTF eTFB eBFT eFBT meet nest in
/-- `yxy ~ yyz` gives `yxy ~ zyy`, through the squares of two letters, which pass each other -/
theorem FTF_BFF_of_FTF_FFB (h : K (tri F T F) (tri F F B)) : K (tri F T F) (tri B F F) :=
  (ClosingPairs.FTF_BFF_of_squares carry pullF pullB eTFB eBFT meet nest (ClosingPairs.squares_of_FFB_FTF carry pullF
    pullB eBTF eFBT meet nest (Base6.symm meet nest pullF h) T))

include carry pullF pullB eFTB eTFB eBFT eFBT meet nest in
/-- `zxy ~ xyy` gives `yxz ~ yyx`, through the squares of two letters, which pass each other -/
theorem FTB_FFT_of_BTF_TFF (h : K (tri B T F) (tri T F F)) : K (tri F T B) (tri F F T) :=
  (Base6.symm meet nest pullF (ClosingPairs.FFT_FTB_of_squares carry pullF pullB eFTB eTFB meet nest
    (ClosingPairs.squares_of_BTF_TFF carry pullF pullB eTFB eBFT eFBT meet nest h T)))

include carry pullF pullB eBTF eTFB eBFT eTBF meet nest in
/-- `zxy ~ yzy` gives `yxz ~ yzy`, through the squares of two letters, which pass each other -/
theorem FTB_FBF_of_BTF_FBF (h : K (tri B T F) (tri F B F)) : K (tri F T B) (tri F B F) :=
  (Base6.symm meet nest pullF (ClosingPairs.FBF_FTB_of_squares carry pullF pullB eTFB eTBF meet nest
    (ClosingPairs.squares_of_FBF_BTF carry pullF pullB eBTF eTFB eBFT meet nest (Base6.symm meet nest pullF h) T)))

include carry pullF pullB eBTF eBFT eFBT meet nest in
/-- `zxy ~ zyz` gives `yxz ~ zyz`, through the squares of two letters, which pass each other -/
theorem FTB_BFB_of_BTF_BFB (h : K (tri B T F) (tri B F B)) : K (tri F T B) (tri B F B) :=
  (ClosingPairs.FTB_BFB_of_squares carry pullF pullB eBFT meet nest (ClosingPairs.squares_of_BFB_BTF carry pullF pullB
    eBTF eFBT meet nest (Base6.symm meet nest pullF h) T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `zxy ~ xzz` gives `yxz ~ zzx`, through `yyy ~ xzx` -/
theorem FTB_BBT_of_BTF_TBB (h : K (tri B T F) (tri T B B)) : K (tri F T B) (tri B B T) :=
  (ClosingPairs.FTB_BBT_of_cube carry pullF pullB eBTF eFTB eTFB eBFT eTBF meet nest (ClosingPairs.cube_of_BTF_TBB
    carry pullF pullB eTFB eBFT eTBF eFBT meet nest h))

include carry pullF pullB eBTF eTFB eBFT eFBT meet nest in
/-- `xyy ~ yzy` gives `yyx ~ yzy`, through the squares of two letters, which pass each other -/
theorem FFT_FBF_of_TFF_FBF (h : K (tri T F F) (tri F B F)) : K (tri F F T) (tri F B F) :=
  (ClosingPairs.FFT_FBF_of_squares carry pullF pullB eTFB eBFT meet nest (ClosingPairs.squares_of_FBF_TFF carry pullF
    pullB eBTF eFBT meet nest (Base6.symm meet nest pullF h) T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `xyy ~ yxz` gives `yyx ~ zxy`, through `yyy ~ xzx` -/
theorem FFT_BTF_of_TFF_FTB (h : K (tri T F F) (tri F T B)) : K (tri F F T) (tri B T F) :=
  (ClosingPairs.FFT_BTF_of_cube carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    (ClosingPairs.cube_of_FTB_TFF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest
    pullF h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `xyy ~ zyz` gives `yyx ~ zyz`, through the squares of two letters, which pass each other -/
theorem FFT_BFB_of_TFF_BFB (h : K (tri T F F) (tri B F B)) : K (tri F F T) (tri B F B) :=
  (ClosingPairs.FFT_BFB_of_squares carry pullF pullB eTFB eBFT eFBT meet nest (ClosingPairs.squares_of_BFB_TFF carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest pullF h) T))

include carry pullF pullB eTFB eBFT meet nest in
/-- `xyy ~ xzz` gives `yyx ~ zzx`, through the squares of two letters, which pass each other -/
theorem FFT_BBT_of_TFF_TBB (h : K (tri T F F) (tri T B B)) : K (tri F F T) (tri B B T) :=
  (ClosingPairs.FFT_BBT_of_squares carry pullF pullB eTFB eBFT meet nest (ClosingPairs.squares_of_TFF_TBB carry pullF
    pullB eTFB eBFT meet nest h T))

include carry pullF pullB meet nest in
/-- `yyy ~ zzy` gives `yyy ~ yzz`, through the squares of two letters, which pass each other -/
theorem FFF_FBB_of_FFF_BBF (h : K (tri F F F) (tri B B F)) : K (tri F F F) (tri F B B) :=
  (ClosingPairs.FFF_FBB_of_squares carry pullF pullB meet nest (ClosingPairs.squares_of_FFF_BBF carry pullF pullB meet
    nest h F))

include carry pullF pullB eTFB eBFT meet nest in
/-- `yyy ~ xyz` gives `yyy ~ zyx`, through the squares of two letters, which pass each other -/
theorem FFF_BFT_of_FFF_TFB (h : K (tri F F F) (tri T F B)) : K (tri F F F) (tri B F T) :=
  (ClosingPairs.FFF_BFT_of_squares carry pullF pullB eBFT meet nest (ClosingPairs.squares_of_FFF_TFB carry pullF pullB
    eTFB eBFT meet nest h T))

include carry pullF pullB meet nest in
/-- `yyy ~ yzz` gives `yyy ~ zzy`, through the squares of two letters, which pass each other -/
theorem FFF_BBF_of_FFF_FBB (h : K (tri F F F) (tri F B B)) : K (tri F F F) (tri B B F) :=
  (ClosingPairs.FFF_BBF_of_squares carry pullF pullB meet nest (ClosingPairs.squares_of_FFF_FBB carry pullF pullB meet
    nest h F))

include carry pullF pullB eFTB eBFT eFBT meet nest in
/-- `zyy ~ xzy` gives `yyz ~ yzx`, through the squares of two letters, which pass each other -/
theorem FFB_FBT_of_BFF_TBF (h : K (tri B F F) (tri T B F)) : K (tri F F B) (tri F B T) :=
  (ClosingPairs.FFB_FBT_of_squares carry pullF pullB eFBT meet nest (ClosingPairs.squares_of_BFF_TBF carry pullF pullB
    eFTB eBFT meet nest h T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `zyy ~ xxz` gives `yyz ~ zxx`, through `yzy ~ zyz` -/
theorem FFB_BTT_of_BFF_TTB (h : K (tri B F F) (tri T T B)) : K (tri F F B) (tri B T T) :=
  (ClosingPairs.FFB_BTT_of_braid carry pullF pullB eTFB eBFT eTBF eFBT meet nest (ClosingPairs.braid_of_BFF_TTB carry
    pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest h))

include carry pullF pullB meet nest in
/-- `zyy ~ zzz` gives `yyz ~ zzz`, through the squares of two letters, which pass each other -/
theorem FFB_BBB_of_BFF_BBB (h : K (tri B F F) (tri B B B)) : K (tri F F B) (tri B B B) :=
  (ClosingPairs.FFB_BBB_of_squares carry pullF pullB meet nest (ClosingPairs.squares_of_BFF_BBB carry pullF pullB meet
    nest h F))

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzy ~ xxz` gives `yzx ~ zxx`, through the squares of two letters, which pass each other -/
theorem FBT_BTT_of_TBF_TTB (h : K (tri T B F) (tri T T B)) : K (tri F B T) (tri B T T) :=
  (ClosingPairs.FBT_BTT_of_squares carry pullF pullB eTBF eFBT meet nest (ClosingPairs.squares_of_TBF_TTB carry pullF
    pullB eBTF eFTB eBFT eFBT meet nest h T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `xzy ~ yyz` gives `yzx ~ zyy`, through `yyy ~ xzx` -/
theorem FBT_BFF_of_TBF_FFB (h : K (tri T B F) (tri F F B)) : K (tri F B T) (tri B F F) :=
  (ClosingPairs.FBT_BFF_of_cube carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    (ClosingPairs.cube_of_FFB_TBF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest
    pullF h)))

include carry pullF pullB eTBF eFBT meet nest in
/-- `xzy ~ zzz` gives `yzx ~ zzz`, through the squares of two letters, which pass each other -/
theorem FBT_BBB_of_TBF_BBB (h : K (tri T B F) (tri B B B)) : K (tri F B T) (tri B B B) :=
  (ClosingPairs.FBT_BBB_of_squares carry pullF pullB eFBT meet nest (ClosingPairs.squares_of_BBB_TBF carry pullF pullB
    eTBF eFBT meet nest (Base6.symm meet nest pullF h) T))

include carry pullF pullB eFTB eBFT eFBT meet nest in
/-- `yzy ~ yxz` gives `yzy ~ zxy`, through the squares of two letters, which pass each other -/
theorem FBF_BTF_of_FBF_FTB (h : K (tri F B F) (tri F T B)) : K (tri F B F) (tri B T F) :=
  (ClosingPairs.FBF_BTF_of_squares carry pullF pullB eFBT meet nest (ClosingPairs.squares_of_FBF_FTB carry pullF pullB
    eFTB eBFT meet nest h T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yzy ~ xzz` gives `yzy ~ zzx`, through the squares of two letters, which pass each other -/
theorem FBF_BBT_of_FBF_TBB (h : K (tri F B F) (tri T B B)) : K (tri F B F) (tri B B T) :=
  (ClosingPairs.FBF_BBT_of_squares carry pullF pullB eBFT eTBF eFBT meet nest (ClosingPairs.squares_of_FBF_TBB carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h T))

include carry pullF pullB eFTB eBFT eTBF eFBT meet nest in
/-- `zzy ~ zxz` gives `yzz ~ zxz`, through the squares of two letters, which pass each other -/
theorem FBB_BTB_of_BBF_BTB (h : K (tri B B F) (tri B T B)) : K (tri F B B) (tri B T B) :=
  (ClosingPairs.FBB_BTB_of_squares carry pullF pullB eTBF eFBT meet nest (ClosingPairs.squares_of_BBF_BTB carry pullF
    pullB eFTB eBFT meet nest h T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `zzy ~ xyz` gives `yzz ~ zyx`, through `yyy ~ xzx` -/
theorem FBB_BFT_of_BBF_TFB (h : K (tri B B F) (tri T F B)) : K (tri F B B) (tri B F T) :=
  (ClosingPairs.FBB_BFT_of_cube carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest (ClosingPairs.cube_of_BBF_TFB
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h))

include carry pullF pullB eTFB eBFT meet nest in
/-- `xxz ~ yyz` gives `zxx ~ zyy`, through the squares of two letters, which pass each other -/
theorem BTT_BFF_of_TTB_FFB (h : K (tri T T B) (tri F F B)) : K (tri B T T) (tri B F F) :=
  (Base6.symm meet nest pullF (ClosingPairs.BFF_BTT_of_squares carry pullF pullB eTFB meet nest
    (ClosingPairs.squares_of_FFB_TTB carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF h) T)))

include carry pullF pullB eTBF eFBT meet nest in
/-- `xxz ~ zzz` gives `zxx ~ zzz`, through the squares of two letters, which pass each other -/
theorem BTT_BBB_of_TTB_BBB (h : K (tri T T B) (tri B B B)) : K (tri B T T) (tri B B B) :=
  (Base6.symm meet nest pullF (ClosingPairs.BBB_BTT_of_squares carry pullF pullB eTBF meet nest
    (ClosingPairs.squares_of_BBB_TTB carry pullF pullB eFBT meet nest (Base6.symm meet nest pullF h) T)))

include carry pullF pullB eFTB eTFB eTBF eFBT meet nest in
/-- `yxz ~ zyz` gives `zxy ~ zyz`, through the squares of two letters, which pass each other -/
theorem BTF_BFB_of_FTB_BFB (h : K (tri F T B) (tri B F B)) : K (tri B T F) (tri B F B) :=
  (Base6.symm meet nest pullF (ClosingPairs.BFB_BTF_of_squares carry pullF pullB eTFB eTBF meet nest
    (ClosingPairs.squares_of_FTB_BFB carry pullF pullB eFTB eTBF eFBT meet nest h T)))

include carry pullF pullB eBTF eBFT eTBF eFBT meet nest in
/-- `yxz ~ xzz` gives `zxy ~ zzx`, through the squares of two letters, which pass each other -/
theorem BTF_BBT_of_FTB_TBB (h : K (tri F T B) (tri T B B)) : K (tri B T F) (tri B B T) :=
  (Base6.symm meet nest pullF (ClosingPairs.BBT_BTF_of_squares carry pullF pullB eBTF eTBF meet nest
    (ClosingPairs.squares_of_FTB_TBB carry pullF pullB eBFT eTBF eFBT meet nest h T)))

include carry pullF pullB eFTB eTFB eTBF eFBT meet nest in
/-- `zxz ~ xyz` gives `zxz ~ zyx`, through the squares of two letters, which pass each other -/
theorem BTB_BFT_of_BTB_TFB (h : K (tri B T B) (tri T F B)) : K (tri B T B) (tri B F T) :=
  (Base6.symm meet nest pullF (ClosingPairs.BFT_BTB_of_squares carry pullF pullB eFTB eTBF eFBT meet nest
    (ClosingPairs.squares_of_BTB_TFB carry pullF pullB eTFB eTBF eFBT meet nest h T)))

include carry pullF pullB eBTF eTFB eTBF eFBT meet nest in
/-- `zxz ~ yzz` gives `zxz ~ zzy`, through the squares of two letters, which pass each other -/
theorem BTB_BBF_of_BTB_FBB (h : K (tri B T B) (tri F B B)) : K (tri B T B) (tri B B F) :=
  (Base6.symm meet nest pullF (ClosingPairs.BBF_BTB_of_squares carry pullF pullB eTBF meet nest
    (ClosingPairs.squares_of_FBB_BTB carry pullF pullB eBTF eTFB eFBT meet nest (Base6.symm meet nest pullF h) T)))

include carry pullF pullB eBTF eBFT eFBT meet nest in
/-- `xyz ~ yzz` gives `zyx ~ zzy`, through the squares of two letters, which pass each other -/
theorem BFT_BBF_of_TFB_FBB (h : K (tri T F B) (tri F B B)) : K (tri B F T) (tri B B F) :=
  (ClosingPairs.BFT_BBF_of_squares carry pullF pullB eBFT meet nest (ClosingPairs.squares_of_FBB_TFB carry pullF pullB
    eBTF eFBT meet nest (Base6.symm meet nest pullF h) T))

include carry pullF pullB meet nest in
/-- `yyz ~ zzz` gives `zyy ~ zzz`, through the squares of two letters, which pass each other -/
theorem BFF_BBB_of_FFB_BBB (h : K (tri F F B) (tri B B B)) : K (tri B F F) (tri B B B) :=
  (ClosingPairs.BFF_BBB_of_squares carry pullF pullB meet nest (ClosingPairs.squares_of_FFB_BBB carry pullF pullB meet
    nest h F))

include carry pullF pullB eFTB eBFT eTBF eFBT meet nest in
/-- `zyz ~ xzz` gives `zyz ~ zzx`, through the squares of two letters, which pass each other -/
theorem BFB_BBT_of_BFB_TBB (h : K (tri B F B) (tri T B B)) : K (tri B F B) (tri B B T) :=
  (ClosingPairs.BFB_BBT_of_squares carry pullF pullB eTBF eFBT meet nest (ClosingPairs.squares_of_BFB_TBB carry pullF
    pullB eFTB eBFT meet nest h T))

end Lines
end ReadBackwards
end Tristar3
