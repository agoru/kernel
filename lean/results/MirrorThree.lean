module

prelude
public import Base6
public import SpineSix
public import MetaClose
public import MetaInst
public import CollapseForms
public import ClosingPairs

/-! Mirror cancellation at length three. For each of the 351 pairs of words of three letters, the tie of their fifth powers,
`s5(u) ~ s5(v)`, gives `u ~ v` over the eleven lines. The fifth powers of a word, put in front of the word read backwards,
are three laps, so their tie gives the tie of the two words read backwards (`words_turned`). From there:

* at 240 pairs the heap separates the two words, and the tie of the words read backwards ties the letters
  (`CollapseForms`), so it ties `u` and `v`;
* at 108 pairs the tie of the words read backwards gives one of the four ties of `ClosingPairs`, and that tie gives
  `u ~ v`;
* at the three pairs `aba ~ cbc` the words are palindromes, and the tie is `u ~ v` itself. -/

@[expose] public section

namespace Tristar3
namespace MirrorThree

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

include carry pullF pullB meet nest in
/-- six words `a`, ..., `f`, the fifth power of each in front of the word itself a lap, `s5(x) x`, which passes `a`, `b`, `d`
and `e`: the tie of the fifth powers of `abc` and `def` gives the tie of `cba` and `fed` -/
theorem words_turned {a b c d e f t : Word}
    (la : K (tri (tri a (tri a a a) a) a t) (tri (tri T (tri T T T) T) T t)) (pa : K (tri (tri T (tri T T T) T) T a) (tri a (tri T (tri T T T) T) T))
    (lb : K (tri (tri b (tri b b b) b) b t) (tri (tri T (tri T T T) T) T t)) (pb : K (tri (tri T (tri T T T) T) T b) (tri b (tri T (tri T T T) T) T))
    (lc : K (tri (tri c (tri c c c) c) c t) (tri (tri T (tri T T T) T) T t))
    (ld : K (tri (tri d (tri d d d) d) d t) (tri (tri T (tri T T T) T) T t)) (pd : K (tri (tri T (tri T T T) T) T d) (tri d (tri T (tri T T T) T) T))
    (le : K (tri (tri e (tri e e e) e) e t) (tri (tri T (tri T T T) T) T t)) (pe : K (tri (tri T (tri T T T) T) T e) (tri e (tri T (tri T T T) T) T))
    (lf : K (tri (tri f (tri f f f) f) f t) (tri (tri T (tri T T T) T) T t))
    (h : K (tri (tri a (tri a a a) a) (tri b (tri b b b) b) (tri c (tri c c c) c)) (tri (tri d (tri d d d) d) (tri e (tri e e e) e) (tri f (tri f f f) f))) :
    K (tri c b a) (tri f e d) :=
  MetaClose.close_fwd carry pullF pullB meet nest (MetaClose.lam_act carry pullF pullB meet nest la lb lc
    (MetaClose.pass_act carry pullF pullB meet nest pb (MetaClose.pass_act carry pullF pullB meet nest pb pb pb) pb)
    (MetaClose.pass_act carry pullF pullB meet nest pa (MetaClose.pass_act carry pullF pullB meet nest pa pa pa) pa)
    (MetaClose.pass_act carry pullF pullB meet nest pa (MetaClose.pass_act carry pullF pullB meet nest pa pa pa) pa)
    T) (MetaClose.lam_act carry pullF pullB meet nest ld le lf (MetaClose.pass_act carry pullF pullB meet nest pe
    (MetaClose.pass_act carry pullF pullB meet nest pe pe pe) pe) (MetaClose.pass_act carry pullF pullB meet nest pd
    (MetaClose.pass_act carry pullF pullB meet nest pd pd pd) pd) (MetaClose.pass_act carry pullF pullB meet nest pd
    (MetaClose.pass_act carry pullF pullB meet nest pd pd pd) pd) T) (Base6.refl meet nest pullF (tri (tri (tri T (tri
    T T T) T) T (tri (tri T (tri T T T) T) T (tri T (tri T T T) T))) T T)) h

include carry pullF pullB meet nest in
/-- three ties, one in each place -/
theorem cong3 {a b c a' b' c' : Word} (ha : K a a') (hb : K b b') (hc : K c c') : K (tri a b c) (tri a' b' c') :=
  Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest b c ha)
    (Base6.trans meet nest pullF (carry _ _ a' c hb) (MetaClose.k3 carry pullF pullB meet nest a' b' hc))

include carry pullF pullB eBTF meet nest in
/-- where `x` and `y` are tied, so are `z` and `x` -/
theorem tie_BT (h : K T F) :
    K B T :=
  MetaClose.collapse_third carry pullF pullB meet nest eBTF (Base6.symm meet nest pullF h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(yyz)` gives `yyy ~ zyy`, which ties the letters -/
theorem mirror_FFF_FFB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri F (tri
  F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F F F) (tri F F B) :=
  have hb : K (tri F F F) (tri B F F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFF_BFF carry pullF pullB eBFT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.refl meet nest pullF F) (Base6.symm meet
    nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(yyx)` gives `yyy ~ xyy`, which ties the letters -/
theorem mirror_FFF_FFT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri F (tri
  F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F F F) (tri F F T) :=
  have hb : K (tri F F F) (tri T F F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFF_FFF carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.refl meet nest pullF F) (Base6.symm meet
    nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(yzy)` gives `yyy ~ yzy`, which ties the letters -/
theorem mirror_FFF_FBF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri F (tri
  F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F F F) (tri F B F) :=
  have hb : K (tri F F F) (tri F B F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFF_FBF carry pullF pullB eTFB meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(yzz)` gives `yyy ~ zzy`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FFF_FBB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri F (tri
  F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F F F) (tri F B B) :=
  have hb : K (tri F F F) (tri B B F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFF_FBB_of_squares carry pullF pullB meet nest (ClosingPairs.squares_of_FFF_BBF carry pullF pullB meet
    nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(yzx)` gives `yyy ~ xzy`, which ties the letters -/
theorem mirror_FFF_FBT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri F (tri
  F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F F F) (tri F B T) :=
  have hb : K (tri F F F) (tri T B F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBF_FFF carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(yxy)` gives `yyy ~ yxy`, which ties the letters -/
theorem mirror_FFF_FTF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F F F) (tri F T F) :=
  have hb : K (tri F F F) (tri F T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTF_FFF carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.symm meet nest pullF ht) (Base6.refl meet
    nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(yxz)` gives `yyy ~ zxy`, which ties the letters -/
theorem mirror_FFF_FTB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F F F) (tri F T B) :=
  have hb : K (tri F F F) (tri B T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFF_BTF carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.symm meet nest pullF ht) (Base6.symm meet
    nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(yxx)` gives `yyy ~ xxy`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FFF_FTT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F F F) (tri F T T) :=
  have hb : K (tri F F F) (tri T T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFF_FTT_of_squares carry pullF pullB eTFB meet nest (ClosingPairs.squares_of_FFF_TTF carry pullF pullB
    eBFT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(zyy)` gives `yyy ~ yyz`, which ties the letters -/
theorem mirror_FFF_BFF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F F F) (tri B F F) :=
  have hb : K (tri F F F) (tri F F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFF_FFB carry pullF pullB eTFB meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF F) (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(zyz)` gives `yyy ~ zyz`, which ties the letters -/
theorem mirror_FFF_BFB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F F F) (tri B F B) :=
  have hb : K (tri F F F) (tri B F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFF_BFB carry pullF pullB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF F) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(zyx)` gives `yyy ~ xyz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FFF_BFT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F F F) (tri B F T) :=
  have hb : K (tri F F F) (tri T F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFF_BFT_of_squares carry pullF pullB eBFT meet nest (ClosingPairs.squares_of_FFF_TFB carry pullF pullB
    eTFB eBFT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(zzy)` gives `yyy ~ yzz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FFF_BBF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F F F) (tri B B F) :=
  have hb : K (tri F F F) (tri F B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFF_BBF_of_squares carry pullF pullB meet nest (ClosingPairs.squares_of_FFF_FBB carry pullF pullB meet
    nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(zzz)` gives `yyy ~ zzz`, which ties the letters -/
theorem mirror_FFF_BBB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F F F) (tri B B B) :=
  have hb : K (tri F F F) (tri B B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFF_BBB carry pullF pullB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB
    eBTF meet nest ht) ht)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF
    meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(zzx)` gives `yyy ~ xzz`, which ties the letters -/
theorem mirror_FFF_BBT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F F F) (tri B B T) :=
  have hb : K (tri F F F) (tri T B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBB_FFF carry pullF pullB eTFB eTBF meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB
    eBTF meet nest ht) ht)) (Base6.symm meet nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(zxy)` gives `yyy ~ yxz`, which ties the letters -/
theorem mirror_FFF_BTF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F F F) (tri B T F) :=
  have hb : K (tri F F F) (tri F T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTB_FFF carry pullF pullB eBTF eFTB eTFB eBFT eTBF meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF ht) (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(zxz)` gives `yyy ~ zxz`, hence `yyy ~ zxz`, which gives the pair -/
theorem mirror_FFF_BTB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F F F) (tri B T B) :=
  have hb : K (tri F F F) (tri B T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  hb

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(zxx)` gives `yyy ~ xxz`, which ties the letters -/
theorem mirror_FFF_BTT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F F F) (tri B T T) :=
  have hb : K (tri F F F) (tri T T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTB_FFF carry pullF pullB eFTB eTFB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF ht) (Base6.symm meet nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(xyy)` gives `yyy ~ yyx`, which ties the letters -/
theorem mirror_FFF_TFF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F F F) (tri T F F) :=
  have hb : K (tri F F F) (tri F F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFT_FFF carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.refl meet nest pullF F) (Base6.refl meet
    nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(xyz)` gives `yyy ~ zyx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FFF_TFB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F F F) (tri T F B) :=
  have hb : K (tri F F F) (tri B F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFF_TFB_of_squares carry pullF pullB eTFB meet nest (ClosingPairs.squares_of_FFF_BFT carry pullF pullB
    eBFT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(xyx)` gives `yyy ~ xyx`, which ties the letters -/
theorem mirror_FFF_TFT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F F F) (tri T F T) :=
  have hb : K (tri F F F) (tri T F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFT_FFF carry pullF pullB eBTF eFTB eTFB eBFT meet nest (Base6.symm meet nest
    pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.refl meet nest pullF F) (Base6.symm meet
    nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(xzy)` gives `yyy ~ yzx`, which ties the letters -/
theorem mirror_FFF_TBF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F F F) (tri T B F) :=
  have hb : K (tri F F F) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFF_FBT carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.symm meet nest pullF (Base6.trans meet
    nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(xzz)` gives `yyy ~ zzx`, which ties the letters -/
theorem mirror_FFF_TBB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F F F) (tri T B B) :=
  have hb : K (tri F F F) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFF_BBT carry pullF pullB eBFT eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.symm meet nest pullF (Base6.trans meet
    nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(xzx)` gives `yyy ~ xzx`, hence `yyy ~ zxz`, which gives the pair -/
theorem mirror_FFF_TBT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F F F) (tri T B T) :=
  have hb : K (tri F F F) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFF_TBT_of_cube carry pullF pullB eTFB eBFT meet nest (ClosingPairs.cube_of_FFF_TBT carry pullF pullB
    eTFB eBFT meet nest hb))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(xxy)` gives `yyy ~ yxx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FFF_TTF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F F F) (tri T T F) :=
  have hb : K (tri F F F) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFF_TTF_of_squares carry pullF pullB eTFB meet nest (ClosingPairs.squares_of_FFF_FTT carry pullF pullB
    eBFT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(xxz)` gives `yyy ~ zxx`, which ties the letters -/
theorem mirror_FFF_TTB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F F F) (tri T T B) :=
  have hb : K (tri F F F) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFF_BTT carry pullF pullB eBFT eTBF meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.symm meet nest pullF ht) (Base6.symm meet
    nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyy) ~ s5(xxx)` gives `yyy ~ xxx`, which ties the letters -/
theorem mirror_FFF_TTT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F F F) (tri T T T) :=
  have hb : K (tri F F F) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTT_FFF carry pullF pullB eFTB eTFB eBFT meet nest (Base6.symm meet nest pullF
    hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.symm meet nest pullF ht) (Base6.symm meet
    nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(yyx)` gives `zyy ~ xyy`, which ties the letters -/
theorem mirror_FFB_FFT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri F (tri
  F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F F B) (tri F F T) :=
  have hb : K (tri B F F) (tri T F F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFF_BFF carry pullF pullB eFTB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.refl meet nest pullF F) (tie_BT carry pullF
    pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(yzy)` gives `zyy ~ yzy`, which ties the letters -/
theorem mirror_FFB_FBF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri F (tri
  F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F F B) (tri F B F) :=
  have hb : K (tri B F F) (tri F B F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBF_BFF carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.trans meet nest pullF (tie_BT carry pullF pullB
    eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(yzz)` gives `zyy ~ zzy`, which ties the letters -/
theorem mirror_FFB_FBB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri F (tri
  F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F F B) (tri F B B) :=
  have hb : K (tri B F F) (tri B B F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BFF_BBF carry pullF pullB eTBF meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(yzx)` gives `zyy ~ xzy`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FFB_FBT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri F (tri
  F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F F B) (tri F B T) :=
  have hb : K (tri B F F) (tri T B F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFB_FBT_of_squares carry pullF pullB eFBT meet nest (ClosingPairs.squares_of_BFF_TBF carry pullF pullB
    eFTB eBFT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(yxy)` gives `zyy ~ yxy`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FFB_FTF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F F B) (tri F T F) :=
  have hb : K (tri B F F) (tri F T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFB_FTF_of_squares carry pullF pullB eTFB meet nest (ClosingPairs.squares_of_FTF_BFF carry pullF pullB
    eFTB eBFT eTBF meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(yxz)` gives `zyy ~ zxy`, which ties the letters -/
theorem mirror_FFB_FTB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F F B) (tri F T B) :=
  have hb : K (tri B F F) (tri B T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BTF_BFF carry pullF pullB eTBF eFBT meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.symm meet nest pullF ht) (Base6.refl meet
    nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(yxx)` gives `zyy ~ xxy`, which ties the letters -/
theorem mirror_FFB_FTT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F F B) (tri F T T) :=
  have hb : K (tri B F F) (tri T T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTF_BFF carry pullF pullB eBTF eFTB eTFB eBFT eTBF meet nest (Base6.symm
    meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.symm meet nest pullF ht) (tie_BT carry
    pullF pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(zyy)` gives `zyy ~ yyz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FFB_BFF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F F B) (tri B F F) :=
  have hb : K (tri B F F) (tri F F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFB_BFF_of_squares carry pullF pullB meet nest (ClosingPairs.squares_of_FFB_BFF carry pullF pullB eBFT
    eTBF meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(zyz)` gives `zyy ~ zyz`, which ties the letters -/
theorem mirror_FFB_BFB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F F B) (tri B F B) :=
  have hb : K (tri B F F) (tri B F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BFF_BFB carry pullF pullB eTBF meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF F) (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(zyx)` gives `zyy ~ xyz`, which ties the letters -/
theorem mirror_FFB_BFT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F F B) (tri B F T) :=
  have hb : K (tri B F F) (tri T F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFB_BFF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm
    meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF F) (tie_BT carry pullF pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(zzy)` gives `zyy ~ yzz`, which ties the letters -/
theorem mirror_FFB_BBF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F F B) (tri B B F) :=
  have hb : K (tri B F F) (tri F B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBB_BFF carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB
    eBTF meet nest ht) ht)) (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(zzz)` gives `zyy ~ zzz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FFB_BBB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F F B) (tri B B B) :=
  have hb : K (tri B F F) (tri B B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFB_BBB_of_squares carry pullF pullB meet nest (ClosingPairs.squares_of_BFF_BBB carry pullF pullB meet
    nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(zzx)` gives `zyy ~ xzz`, which ties the letters -/
theorem mirror_FFB_BBT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F F B) (tri B B T) :=
  have hb : K (tri B F F) (tri T B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBB_BFF carry pullF pullB eBTF eFTB eBFT eTBF meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB
    eBTF meet nest ht) ht)) (tie_BT carry pullF pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(zxy)` gives `zyy ~ yxz`, which ties the letters -/
theorem mirror_FFB_BTF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F F B) (tri B T F) :=
  have hb : K (tri B F F) (tri F T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTB_BFF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm
    meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF ht) (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(zxz)` gives `zyy ~ zxz`, which ties the letters -/
theorem mirror_FFB_BTB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F F B) (tri B T B) :=
  have hb : K (tri B F F) (tri B T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BTB_BFF carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF ht) (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(zxx)` gives `zyy ~ xxz`, hence `yzy ~ zyz`, which gives the pair -/
theorem mirror_FFB_BTT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F F B) (tri B T T) :=
  have hb : K (tri B F F) (tri T T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFB_BTT_of_braid carry pullF pullB eTFB eBFT eTBF eFBT meet nest (ClosingPairs.braid_of_BFF_TTB carry
    pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest hb))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(xyy)` gives `zyy ~ yyx`, which ties the letters -/
theorem mirror_FFB_TFF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F F B) (tri T F F) :=
  have hb : K (tri B F F) (tri F F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFT_BFF carry pullF pullB eBFT eTBF meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.refl meet nest pullF F) (Base6.trans meet
    nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(xyz)` gives `zyy ~ zyx`, which ties the letters -/
theorem mirror_FFB_TFB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F F B) (tri T F B) :=
  have hb : K (tri B F F) (tri B F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BFT_BFF carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.refl meet nest pullF F) (Base6.refl meet
    nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(xyx)` gives `zyy ~ xyx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FFB_TFT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F F B) (tri T F T) :=
  have hb : K (tri B F F) (tri T F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFB_TFT_of_squares carry pullF pullB eFTB eTFB meet nest (ClosingPairs.squares_of_BFF_TFT carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(xzy)` gives `zyy ~ yzx`, hence `yyy ~ zxz`, which gives the pair -/
theorem mirror_FFB_TBF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F F B) (tri T B F) :=
  have hb : K (tri B F F) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFB_TBF_of_cube carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest (ClosingPairs.cube_of_FBT_BFF
    carry pullF pullB eBTF eFTB eTFB eBFT meet nest (Base6.symm meet nest pullF hb)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(xzz)` gives `zyy ~ zzx`, which ties the letters -/
theorem mirror_FFB_TBB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F F B) (tri T B B) :=
  have hb : K (tri B F F) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BFF_BBT carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.symm meet nest pullF (Base6.trans meet
    nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(xzx)` gives `zyy ~ xzx`, which ties the letters -/
theorem mirror_FFB_TBT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F F B) (tri T B T) :=
  have hb : K (tri B F F) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBT_BFF carry pullF pullB eBTF eFTB eBFT eTBF meet nest (Base6.symm meet nest
    pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.symm meet nest pullF (Base6.trans meet
    nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (tie_BT carry pullF pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(xxy)` gives `zyy ~ yxx`, which ties the letters -/
theorem mirror_FFB_TTF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F F B) (tri T T F) :=
  have hb : K (tri B F F) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTT_BFF carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.symm meet nest pullF ht) (Base6.trans meet
    nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(xxz)` gives `zyy ~ zxx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FFB_TTB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F F B) (tri T T B) :=
  have hb : K (tri B F F) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFB_TTB_of_squares carry pullF pullB eTFB meet nest (ClosingPairs.squares_of_BFF_BTT carry pullF pullB
    eBFT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyz) ~ s5(xxx)` gives `zyy ~ xxx`, which ties the letters -/
theorem mirror_FFB_TTT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F F B) (tri T T T) :=
  have hb : K (tri B F F) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTT_BFF carry pullF pullB eBTF eBFT meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.symm meet nest pullF ht) (tie_BT carry
    pullF pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(yzy)` gives `xyy ~ yzy`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FFT_FBF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri F (tri
  F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F F T) (tri F B F) :=
  have hb : K (tri T F F) (tri F B F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFT_FBF_of_squares carry pullF pullB eTFB eBFT meet nest (ClosingPairs.squares_of_FBF_TFF carry pullF
    pullB eBTF eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(yzz)` gives `xyy ~ zzy`, which ties the letters -/
theorem mirror_FFT_FBB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri F (tri
  F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F F T) (tri F B B) :=
  have hb : K (tri T F F) (tri B B F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFF_BBF carry pullF pullB eBTF eFTB eTFB eBFT eTBF meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF
    meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(yzx)` gives `xyy ~ xzy`, which ties the letters -/
theorem mirror_FFT_FBT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri F (tri
  F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F F T) (tri F B T) :=
  have hb : K (tri T F F) (tri T B F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFF_TBF carry pullF pullB eBFT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(yxy)` gives `xyy ~ yxy`, which ties the letters -/
theorem mirror_FFT_FTF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F F T) (tri F T F) :=
  have hb : K (tri T F F) (tri F T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFF_FTF carry pullF pullB eBTF eTFB meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.symm meet nest pullF ht) ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(yxz)` gives `xyy ~ zxy`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FFT_FTB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F F T) (tri F T B) :=
  have hb : K (tri T F F) (tri B T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFT_FTB_of_squares carry pullF pullB eFTB eTFB meet nest (ClosingPairs.squares_of_BTF_TFF carry pullF
    pullB eTFB eBFT eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(yxx)` gives `xyy ~ xxy`, which ties the letters -/
theorem mirror_FFT_FTT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F F T) (tri F T T) :=
  have hb : K (tri T F F) (tri T T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTF_TFF carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.symm meet nest pullF ht) (Base6.refl meet
    nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(zyy)` gives `xyy ~ yyz`, which ties the letters -/
theorem mirror_FFT_BFF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F F T) (tri B F F) :=
  have hb : K (tri T F F) (tri F F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFF_FFB carry pullF pullB eBTF eTFB meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF F) ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(zyz)` gives `xyy ~ zyz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FFT_BFB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F F T) (tri B F B) :=
  have hb : K (tri T F F) (tri B F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFT_BFB_of_squares carry pullF pullB eTFB eBFT eFBT meet nest (ClosingPairs.squares_of_BFB_TFF carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(zyx)` gives `xyy ~ xyz`, which ties the letters -/
theorem mirror_FFT_BFT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F F T) (tri B F T) :=
  have hb : K (tri T F F) (tri T F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFF_TFB carry pullF pullB eBFT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF F) (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(zzy)` gives `xyy ~ yzz`, which ties the letters -/
theorem mirror_FFT_BBF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F F T) (tri B B F) :=
  have hb : K (tri T F F) (tri F B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFF_FBB carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB
    eBTF meet nest ht) ht)) ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(zzz)` gives `xyy ~ zzz`, which ties the letters -/
theorem mirror_FFT_BBB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F F T) (tri B B B) :=
  have hb : K (tri T F F) (tri B B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFF_BBB carry pullF pullB eTBF meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB
    eBTF meet nest ht) ht)) (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(zzx)` gives `xyy ~ xzz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FFT_BBT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F F T) (tri B B T) :=
  have hb : K (tri T F F) (tri T B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFT_BBT_of_squares carry pullF pullB eTFB eBFT meet nest (ClosingPairs.squares_of_TFF_TBB carry pullF
    pullB eTFB eBFT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(zxy)` gives `xyy ~ yxz`, hence `yyy ~ zxz`, which gives the pair -/
theorem mirror_FFT_BTF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F F T) (tri B T F) :=
  have hb : K (tri T F F) (tri F T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFT_BTF_of_cube carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    (ClosingPairs.cube_of_FTB_TFF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest
    pullF hb)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(zxz)` gives `xyy ~ zxz`, which ties the letters -/
theorem mirror_FFT_BTB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F F T) (tri B T B) :=
  have hb : K (tri T F F) (tri B T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFF_BTB carry pullF pullB eBTF eTFB eBFT eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF ht) (Base6.symm meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(zxx)` gives `xyy ~ xxz`, which ties the letters -/
theorem mirror_FFT_BTT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F F T) (tri B T T) :=
  have hb : K (tri T F F) (tri T T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTB_TFF carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF ht) (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(xyy)` gives `xyy ~ yyx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FFT_TFF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F F T) (tri T F F) :=
  have hb : K (tri T F F) (tri F F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFT_TFF_of_squares carry pullF pullB eTFB meet nest (ClosingPairs.squares_of_FFT_TFF carry pullF pullB
    eBTF eTFB eBFT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(xyz)` gives `xyy ~ zyx`, which ties the letters -/
theorem mirror_FFT_TFB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F F T) (tri T F B) :=
  have hb : K (tri T F F) (tri B F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFF_BFT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.refl meet nest pullF F) (Base6.symm meet
    nest pullF (tie_BT carry pullF pullB eBTF meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(xyx)` gives `xyy ~ xyx`, which ties the letters -/
theorem mirror_FFT_TFT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F F T) (tri T F T) :=
  have hb : K (tri T F F) (tri T F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFT_TFF carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.refl meet nest pullF F) (Base6.refl meet
    nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(xzy)` gives `xyy ~ yzx`, which ties the letters -/
theorem mirror_FFT_TBF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F F T) (tri T B F) :=
  have hb : K (tri T F F) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFF_FBT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.symm meet nest pullF (Base6.trans meet
    nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(xzz)` gives `xyy ~ zzx`, hence `yzy ~ zyz`, which gives the pair -/
theorem mirror_FFT_TBB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F F T) (tri T B B) :=
  have hb : K (tri T F F) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFT_TBB_of_braid carry pullF pullB eBTF eFTB eTFB eBFT meet nest (ClosingPairs.braid_of_BBT_TFF carry
    pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest pullF hb)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(xzx)` gives `xyy ~ xzx`, which ties the letters -/
theorem mirror_FFT_TBT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F F T) (tri T B T) :=
  have hb : K (tri T F F) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFF_TBT carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.symm meet nest pullF (Base6.trans meet
    nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(xxy)` gives `xyy ~ yxx`, which ties the letters -/
theorem mirror_FFT_TTF (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F F T) (tri T T F) :=
  have hb : K (tri T F F) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFF_FTT carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.symm meet nest pullF ht) ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(xxz)` gives `xyy ~ zxx`, which ties the letters -/
theorem mirror_FFT_TTB (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F F T) (tri T T B) :=
  have hb : K (tri T F F) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFF_BTT carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.symm meet nest pullF ht) (Base6.symm meet
    nest pullF (tie_BT carry pullF pullB eBTF meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yyx) ~ s5(xxx)` gives `xyy ~ xxx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FFT_TTT (h : K (tri (tri F (tri F F F) F) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F F T) (tri T T T) :=
  have hb : K (tri T F F) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FFT_TTT_of_squares carry pullF pullB eTFB meet nest (ClosingPairs.squares_of_TFF_TTT carry pullF pullB
    eBFT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(yzz)` gives `yzy ~ zzy`, which ties the letters -/
theorem mirror_FBF_FBB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri F (tri
  F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F B F) (tri F B B) :=
  have hb : K (tri F B F) (tri B B F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBF_BBF carry pullF pullB eBFT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.refl meet nest pullF B) (Base6.symm meet
    nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(yzx)` gives `yzy ~ xzy`, which ties the letters -/
theorem mirror_FBF_FBT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri F (tri
  F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F B F) (tri F B T) :=
  have hb : K (tri F B F) (tri T B F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBF_FBF carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.refl meet nest pullF B) (Base6.symm meet
    nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(yxy)` gives `yzy ~ yxy`, which ties the letters -/
theorem mirror_FBF_FTF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F B F) (tri F T F) :=
  have hb : K (tri F B F) (tri F T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTF_FBF carry pullF pullB eFTB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(yxz)` gives `yzy ~ zxy`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FBF_FTB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F B F) (tri F T B) :=
  have hb : K (tri F B F) (tri B T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FBF_FTB_of_squares carry pullF pullB eTFB eTBF meet nest (ClosingPairs.squares_of_FBF_BTF carry pullF
    pullB eBTF eTFB eBFT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(yxx)` gives `yzy ~ xxy`, which ties the letters -/
theorem mirror_FBF_FTT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F B F) (tri F T T) :=
  have hb : K (tri F B F) (tri T T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTF_FBF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm
    meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.symm meet nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(zyy)` gives `yzy ~ yyz`, which ties the letters -/
theorem mirror_FBF_BFF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F B F) (tri B F F) :=
  have hb : K (tri F B F) (tri F F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFB_FBF carry pullF pullB eTFB eFBT meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)
    (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(zyz)` gives `yzy ~ zyz`, hence `yzy ~ zyz`, which gives the pair -/
theorem mirror_FBF_BFB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F B F) (tri B F B) :=
  have hb : K (tri F B F) (tri B F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  hb

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(zyx)` gives `yzy ~ xyz`, which ties the letters -/
theorem mirror_FBF_BFT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F B F) (tri B F T) :=
  have hb : K (tri F B F) (tri T F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFB_FBF carry pullF pullB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest
    pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)
    (Base6.symm meet nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(zzy)` gives `yzy ~ yzz`, which ties the letters -/
theorem mirror_FBF_BBF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F B F) (tri B B F) :=
  have hb : K (tri F B F) (tri F B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBF_FBB carry pullF pullB eBFT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF B) (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(zzz)` gives `yzy ~ zzz`, which ties the letters -/
theorem mirror_FBF_BBB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F B F) (tri B B B) :=
  have hb : K (tri F B F) (tri B B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBF_BBB carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF B) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(zzx)` gives `yzy ~ xzz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FBF_BBT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F B F) (tri B B T) :=
  have hb : K (tri F B F) (tri T B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FBF_BBT_of_squares carry pullF pullB eBFT eTBF eFBT meet nest (ClosingPairs.squares_of_FBF_TBB carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(zxy)` gives `yzy ~ yxz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FBF_BTF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F B F) (tri B T F) :=
  have hb : K (tri F B F) (tri F T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FBF_BTF_of_squares carry pullF pullB eFBT meet nest (ClosingPairs.squares_of_FBF_FTB carry pullF pullB
    eFTB eBFT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(zxz)` gives `yzy ~ zxz`, which ties the letters -/
theorem mirror_FBF_BTB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F B F) (tri B T B) :=
  have hb : K (tri F B F) (tri B T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBF_BTB carry pullF pullB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF
    (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(zxx)` gives `yzy ~ xxz`, which ties the letters -/
theorem mirror_FBF_BTT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F B F) (tri B T T) :=
  have hb : K (tri F B F) (tri T T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTB_FBF carry pullF pullB eBTF eFTB eTBF meet nest (Base6.symm meet nest pullF
    hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(xyy)` gives `yzy ~ yyx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FBF_TFF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F B F) (tri T F F) :=
  have hb : K (tri F B F) (tri F F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FBF_TFF_of_squares carry pullF pullB eTFB meet nest (ClosingPairs.squares_of_FFT_FBF carry pullF pullB
    eFTB eBFT eTBF meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(xyz)` gives `yzy ~ zyx`, which ties the letters -/
theorem mirror_FBF_TFB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F B F) (tri T F B) :=
  have hb : K (tri F B F) (tri B F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBF_BFT carry pullF pullB eBTF eFTB eTFB eBFT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB
    eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(xyx)` gives `yzy ~ xyx`, which ties the letters -/
theorem mirror_FBF_TFT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F B F) (tri T F T) :=
  have hb : K (tri F B F) (tri T F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFT_FBF carry pullF pullB eBTF eFTB eTFB eBFT meet nest (Base6.symm meet nest
    pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht) (Base6.symm meet nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(xzy)` gives `yzy ~ yzx`, which ties the letters -/
theorem mirror_FBF_TBF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F B F) (tri T B F) :=
  have hb : K (tri F B F) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBT_FBF carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.refl meet nest pullF B) (Base6.refl meet
    nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(xzz)` gives `yzy ~ zzx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FBF_TBB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F B F) (tri T B B) :=
  have hb : K (tri F B F) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FBF_TBB_of_squares carry pullF pullB eTFB meet nest (ClosingPairs.squares_of_FBF_BBT carry pullF pullB
    eBTF eFTB eTFB eBFT eFBT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(xzx)` gives `yzy ~ xzx`, which is the pair itself -/
theorem mirror_FBF_TBT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F B F) (tri T B T) :=
  (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.lam_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(xxy)` gives `yzy ~ yxx`, which ties the letters -/
theorem mirror_FBF_TTF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F B F) (tri T T F) :=
  have hb : K (tri F B F) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTT_FBF carry pullF pullB eBTF eFTB eTFB eBFT eTBF meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(xxz)` gives `yzy ~ zxx`, which ties the letters -/
theorem mirror_FBF_TTB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F B F) (tri T T B) :=
  have hb : K (tri F B F) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBF_BTT carry pullF pullB eBTF eFTB eTFB eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzy) ~ s5(xxx)` gives `yzy ~ xxx`, hence `yyy ~ zxz`, which gives the pair -/
theorem mirror_FBF_TTT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F B F) (tri T T T) :=
  have hb : K (tri F B F) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FBF_TTT_of_cube carry pullF pullB eTFB eBFT eTBF eFBT meet nest (ClosingPairs.cube_of_FBF_TTT carry
    pullF pullB eBTF eFTB eTFB eBFT meet nest hb))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(yzx)` gives `zzy ~ xzy`, which ties the letters -/
theorem mirror_FBB_FBT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri F (tri
  F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F B B) (tri F B T) :=
  have hb : K (tri B B F) (tri T B F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBF_BBF carry pullF pullB eFTB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.refl meet nest pullF B) (tie_BT carry pullF
    pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(yxy)` gives `zzy ~ yxy`, which ties the letters -/
theorem mirror_FBB_FTF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F B B) (tri F T F) :=
  have hb : K (tri B B F) (tri F T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTF_BBF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm
    meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(yxz)` gives `zzy ~ zxy`, which ties the letters -/
theorem mirror_FBB_FTB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F B B) (tri F T B) :=
  have hb : K (tri B B F) (tri B T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BTF_BBF carry pullF pullB eFBT meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(yxx)` gives `zzy ~ xxy`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FBB_FTT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F B B) (tri F T T) :=
  have hb : K (tri B B F) (tri T T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FBB_FTT_of_squares carry pullF pullB eTBF meet nest (ClosingPairs.squares_of_BBF_TTF carry pullF pullB
    eFBT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(zyy)` gives `zzy ~ yyz`, which ties the letters -/
theorem mirror_FBB_BFF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F B B) (tri B F F) :=
  have hb : K (tri B B F) (tri F F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFB_BBF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm
    meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)
    (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(zyz)` gives `zzy ~ zyz`, which ties the letters -/
theorem mirror_FBB_BFB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F B B) (tri B F B) :=
  have hb : K (tri B B F) (tri B F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BFB_BBF carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)
    (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(zyx)` gives `zzy ~ xyz`, hence `yyy ~ zxz`, which gives the pair -/
theorem mirror_FBB_BFT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F B B) (tri B F T) :=
  have hb : K (tri B B F) (tri T F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FBB_BFT_of_cube carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest (ClosingPairs.cube_of_BBF_TFB
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(zzy)` gives `zzy ~ yzz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FBB_BBF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F B B) (tri B B F) :=
  have hb : K (tri B B F) (tri F B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FBB_BBF_of_squares carry pullF pullB meet nest (ClosingPairs.squares_of_FBB_BBF carry pullF pullB eTFB
    eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(zzz)` gives `zzy ~ zzz`, which ties the letters -/
theorem mirror_FBB_BBB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F B B) (tri B B B) :=
  have hb : K (tri B B F) (tri B B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BBF_BBB carry pullF pullB eTBF meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF B) (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(zzx)` gives `zzy ~ xzz`, which ties the letters -/
theorem mirror_FBB_BBT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F B B) (tri B B T) :=
  have hb : K (tri B B F) (tri T B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBB_BBF carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF B) (tie_BT carry pullF pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(zxy)` gives `zzy ~ yxz`, which ties the letters -/
theorem mirror_FBB_BTF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F B B) (tri B T F) :=
  have hb : K (tri B B F) (tri F T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTB_BBF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm
    meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.trans meet nest pullF (tie_BT
    carry pullF pullB eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(zxz)` gives `zzy ~ zxz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FBB_BTB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F B B) (tri B T B) :=
  have hb : K (tri B B F) (tri B T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FBB_BTB_of_squares carry pullF pullB eTBF eFBT meet nest (ClosingPairs.squares_of_BBF_BTB carry pullF
    pullB eFTB eBFT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(zxx)` gives `zzy ~ xxz`, which ties the letters -/
theorem mirror_FBB_BTT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F B B) (tri B T T) :=
  have hb : K (tri B B F) (tri T T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTB_BBF carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (tie_BT carry pullF pullB eBTF meet nest ht) (tie_BT carry pullF pullB eBTF meet
    nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(xyy)` gives `zzy ~ yyx`, which ties the letters -/
theorem mirror_FBB_TFF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F B B) (tri T F F) :=
  have hb : K (tri B B F) (tri F F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFT_BBF carry pullF pullB eBTF eFTB eTFB eBFT eTBF meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht) (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(xyz)` gives `zzy ~ zyx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FBB_TFB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F B B) (tri T F B) :=
  have hb : K (tri B B F) (tri B F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FBB_TFB_of_squares carry pullF pullB eTFB meet nest (ClosingPairs.squares_of_BFT_BBF carry pullF pullB
    eFTB eTBF eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(xyx)` gives `zzy ~ xyx`, which ties the letters -/
theorem mirror_FBB_TFT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F B B) (tri T F T) :=
  have hb : K (tri B B F) (tri T F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFT_BBF carry pullF pullB eFTB eBFT eTBF eFBT meet nest (Base6.symm meet nest
    pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht) (tie_BT carry pullF pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(xzy)` gives `zzy ~ yzx`, which ties the letters -/
theorem mirror_FBB_TBF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F B B) (tri T B F) :=
  have hb : K (tri B B F) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBT_BBF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm
    meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.refl meet nest pullF B) (Base6.trans meet
    nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(xzz)` gives `zzy ~ zzx`, which ties the letters -/
theorem mirror_FBB_TBB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F B B) (tri T B B) :=
  have hb : K (tri B B F) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BBT_BBF carry pullF pullB eTBF eFBT meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.refl meet nest pullF B) (Base6.refl meet
    nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(xzx)` gives `zzy ~ xzx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FBB_TBT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F B B) (tri T B T) :=
  have hb : K (tri B B F) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FBB_TBT_of_squares carry pullF pullB eFTB eTBF meet nest (ClosingPairs.squares_of_BBF_TBT carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(xxy)` gives `zzy ~ yxx`, hence `yzy ~ zyz`, which gives the pair -/
theorem mirror_FBB_TTF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F B B) (tri T T F) :=
  have hb : K (tri B B F) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FBB_TTF_of_braid carry pullF pullB eBTF eFTB eTFB eBFT meet nest (ClosingPairs.braid_of_FTT_BBF carry
    pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest (Base6.symm meet nest pullF hb)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(xxz)` gives `zzy ~ zxx`, which ties the letters -/
theorem mirror_FBB_TTB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F B B) (tri T T B) :=
  have hb : K (tri B B F) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BTT_BBF carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzz) ~ s5(xxx)` gives `zzy ~ xxx`, which ties the letters -/
theorem mirror_FBB_TTT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F B B) (tri T T T) :=
  have hb : K (tri B B F) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTT_BBF carry pullF pullB eBTF eTBF meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (tie_BT carry pullF pullB eBTF meet nest ht)
    (tie_BT carry pullF pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(yxy)` gives `xzy ~ yxy`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FBT_FTF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F B T) (tri F T F) :=
  have hb : K (tri T B F) (tri F T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FBT_FTF_of_squares carry pullF pullB eBTF eTFB eBFT meet nest (ClosingPairs.squares_of_FTF_TBF carry
    pullF pullB eTFB eBFT eTBF meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(yxz)` gives `xzy ~ zxy`, which ties the letters -/
theorem mirror_FBT_FTB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F B T) (tri F T B) :=
  have hb : K (tri T B F) (tri B T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBF_BTF carry pullF pullB eFTB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(yxx)` gives `xzy ~ xxy`, which ties the letters -/
theorem mirror_FBT_FTT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F B T) (tri F T T) :=
  have hb : K (tri T B F) (tri T T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTF_TBF carry pullF pullB eFTB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(zyy)` gives `xzy ~ yyz`, hence `yyy ~ zxz`, which gives the pair -/
theorem mirror_FBT_BFF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F B T) (tri B F F) :=
  have hb : K (tri T B F) (tri F F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FBT_BFF_of_cube carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    (ClosingPairs.cube_of_FFB_TBF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest
    pullF hb)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(zyz)` gives `xzy ~ zyz`, which ties the letters -/
theorem mirror_FBT_BFB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F B T) (tri B F B) :=
  have hb : K (tri T B F) (tri B F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBF_BFB carry pullF pullB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)
    (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(zyx)` gives `xzy ~ xyz`, which ties the letters -/
theorem mirror_FBT_BFT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F B T) (tri B F T) :=
  have hb : K (tri T B F) (tri T F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFB_TBF carry pullF pullB eBTF eFTB eTBF eFBT meet nest (Base6.symm meet nest
    pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)
    (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(zzy)` gives `xzy ~ yzz`, which ties the letters -/
theorem mirror_FBT_BBF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F B T) (tri B B F) :=
  have hb : K (tri T B F) (tri F B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBF_FBB carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF B) ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(zzz)` gives `xzy ~ zzz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FBT_BBB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F B T) (tri B B B) :=
  have hb : K (tri T B F) (tri B B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FBT_BBB_of_squares carry pullF pullB eFBT meet nest (ClosingPairs.squares_of_BBB_TBF carry pullF pullB
    eTBF eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(zzx)` gives `xzy ~ xzz`, which ties the letters -/
theorem mirror_FBT_BBT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F B T) (tri B B T) :=
  have hb : K (tri T B F) (tri T B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBF_TBB carry pullF pullB eBFT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF B) (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(zxy)` gives `xzy ~ yxz`, which ties the letters -/
theorem mirror_FBT_BTF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F B T) (tri B T F) :=
  have hb : K (tri T B F) (tri F T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBF_FTB carry pullF pullB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (tie_BT carry pullF pullB eBTF meet nest ht) ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(zxz)` gives `xzy ~ zxz`, which ties the letters -/
theorem mirror_FBT_BTB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F B T) (tri B T B) :=
  have hb : K (tri T B F) (tri B T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBF_BTB carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF (tie_BT
    carry pullF pullB eBTF meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(zxx)` gives `xzy ~ xxz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FBT_BTT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F B T) (tri B T T) :=
  have hb : K (tri T B F) (tri T T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FBT_BTT_of_squares carry pullF pullB eTBF eFBT meet nest (ClosingPairs.squares_of_TBF_TTB carry pullF
    pullB eBTF eFTB eBFT eFBT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(xyy)` gives `xzy ~ yyx`, which ties the letters -/
theorem mirror_FBT_TFF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F B T) (tri T F F) :=
  have hb : K (tri T B F) (tri F F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBF_FFT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht) ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(xyz)` gives `xzy ~ zyx`, which ties the letters -/
theorem mirror_FBT_TFB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F B T) (tri T F B) :=
  have hb : K (tri T B F) (tri B F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBF_BFT carry pullF pullB eBTF eFTB eTFB eBFT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht) (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(xyx)` gives `xzy ~ xyx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FBT_TFT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F B T) (tri T F T) :=
  have hb : K (tri T B F) (tri T F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FBT_TFT_of_squares carry pullF pullB eTFB meet nest (ClosingPairs.squares_of_TFT_TBF carry pullF pullB
    eFTB eBFT eTBF meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(xzy)` gives `xzy ~ yzx`, hence `yzx ~ xzy`, which gives the pair -/
theorem mirror_FBT_TBF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F B T) (tri T B F) :=
  have hb : K (tri T B F) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (Base6.symm meet nest pullF hb)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(xzz)` gives `xzy ~ zzx`, which ties the letters -/
theorem mirror_FBT_TBB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F B T) (tri T B B) :=
  have hb : K (tri T B F) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBF_BBT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.refl meet nest pullF B) (Base6.symm meet
    nest pullF (tie_BT carry pullF pullB eBTF meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(xzx)` gives `xzy ~ xzx`, which ties the letters -/
theorem mirror_FBT_TBT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F B T) (tri T B T) :=
  have hb : K (tri T B F) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBT_TBF carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.refl meet nest pullF B) (Base6.refl meet
    nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(xxy)` gives `xzy ~ yxx`, which ties the letters -/
theorem mirror_FBT_TTF (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F B T) (tri T T F) :=
  have hb : K (tri T B F) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBF_FTT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (tie_BT carry pullF pullB eBTF meet nest ht) ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(xxz)` gives `xzy ~ zxx`, hence `yyy ~ zxz`, which gives the pair -/
theorem mirror_FBT_TTB (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F B T) (tri T T B) :=
  have hb : K (tri T B F) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FBT_TTB_of_cube carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest (ClosingPairs.cube_of_BTT_TBF
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest pullF hb)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yzx) ~ s5(xxx)` gives `xzy ~ xxx`, which ties the letters -/
theorem mirror_FBT_TTT (h : K (tri (tri F (tri F F F) F) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F B T) (tri T T T) :=
  have hb : K (tri T B F) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTT_TBF carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(yxz)` gives `yxy ~ zxy`, which ties the letters -/
theorem mirror_FTF_FTB (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F T F) (tri F T B) :=
  have hb : K (tri F T F) (tri B T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTF_BTF carry pullF pullB eTFB meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.refl meet nest pullF T) (Base6.symm meet
    nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(yxx)` gives `yxy ~ xxy`, which ties the letters -/
theorem mirror_FTF_FTT (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F T F) (tri F T T) :=
  have hb : K (tri F T F) (tri T T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTF_FTF carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.refl meet nest pullF T) (Base6.symm meet
    nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(zyy)` gives `yxy ~ yyz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FTF_BFF (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F T F) (tri B F F) :=
  have hb : K (tri F T F) (tri F F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FTF_BFF_of_squares carry pullF pullB eTFB eBFT meet nest (ClosingPairs.squares_of_FFB_FTF carry pullF
    pullB eBTF eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(zyz)` gives `yxy ~ zyz`, which ties the letters -/
theorem mirror_FTF_BFB (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F T F) (tri B F B) :=
  have hb : K (tri F T F) (tri B F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTF_BFB carry pullF pullB eBTF eFTB eTFB eBFT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) ht (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(zyx)` gives `yxy ~ xyz`, which ties the letters -/
theorem mirror_FTF_BFT (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F T F) (tri B F T) :=
  have hb : K (tri F T F) (tri T F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFB_FTF carry pullF pullB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest
    pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) ht (Base6.symm meet nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(zzy)` gives `yxy ~ yzz`, which ties the letters -/
theorem mirror_FTF_BBF (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F T F) (tri B B F) :=
  have hb : K (tri F T F) (tri F B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTF_FBB carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht))
    (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(zzz)` gives `yxy ~ zzz`, hence `yyy ~ zxz`, which gives the pair -/
theorem mirror_FTF_BBB (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F T F) (tri B B B) :=
  have hb : K (tri F T F) (tri B B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FTF_BBB_of_cube carry pullF pullB eBTF eFTB meet nest (ClosingPairs.cube_of_FTF_BBB carry pullF pullB
    eBTF eFTB meet nest hb))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(zzx)` gives `yxy ~ xzz`, which ties the letters -/
theorem mirror_FTF_BBT (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F T F) (tri B B T) :=
  have hb : K (tri F T F) (tri T B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBB_FTF carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht))
    (Base6.symm meet nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(zxy)` gives `yxy ~ yxz`, which ties the letters -/
theorem mirror_FTF_BTF (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F T F) (tri B T F) :=
  have hb : K (tri F T F) (tri F T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTF_FTB carry pullF pullB eBFT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF T) (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(zxz)` gives `yxy ~ zxz`, which is the pair itself -/
theorem mirror_FTF_BTB (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F T F) (tri B T B) :=
  (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.lam_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(zxx)` gives `yxy ~ xxz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FTF_BTT (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F T F) (tri B T T) :=
  have hb : K (tri F T F) (tri T T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FTF_BTT_of_squares carry pullF pullB eTFB eBFT meet nest (ClosingPairs.squares_of_FTF_TTB carry pullF
    pullB eFTB eTFB eBFT eTBF eFBT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(xyy)` gives `yxy ~ yyx`, which ties the letters -/
theorem mirror_FTF_TFF (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F T F) (tri T F F) :=
  have hb : K (tri F T F) (tri F F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTF_FFT carry pullF pullB eFTB eBFT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) ht (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(xyz)` gives `yxy ~ zyx`, which ties the letters -/
theorem mirror_FTF_TFB (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F T F) (tri T F B) :=
  have hb : K (tri F T F) (tri B F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTF_BFT carry pullF pullB eBTF eFTB eTFB eBFT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) ht (Base6.symm meet nest pullF (Base6.trans meet
    nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(xyx)` gives `yxy ~ xyx`, hence `yzy ~ zyz`, which gives the pair -/
theorem mirror_FTF_TFT (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F T F) (tri T F T) :=
  have hb : K (tri F T F) (tri T F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FTF_TFT_of_braid carry pullF pullB eTFB meet nest (ClosingPairs.braid_of_FTF_TFT carry pullF pullB
    eBFT meet nest hb))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(xzy)` gives `yxy ~ yzx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FTF_TBF (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F T F) (tri T B F) :=
  have hb : K (tri F T F) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FTF_TBF_of_squares carry pullF pullB eFTB eTFB meet nest (ClosingPairs.squares_of_FBT_FTF carry pullF
    pullB eTFB eBFT eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(xzz)` gives `yxy ~ zzx`, which ties the letters -/
theorem mirror_FTF_TBB (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F T F) (tri T B B) :=
  have hb : K (tri F T F) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTF_BBT carry pullF pullB eBTF eTFB eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.symm meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF
    meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(xzx)` gives `yxy ~ xzx`, which ties the letters -/
theorem mirror_FTF_TBT (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F T F) (tri T B T) :=
  have hb : K (tri F T F) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBT_FTF carry pullF pullB eBTF eFTB eTFB eBFT meet nest (Base6.symm meet nest
    pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.symm meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht)) (Base6.symm meet nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(xxy)` gives `yxy ~ yxx`, which ties the letters -/
theorem mirror_FTF_TTF (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F T F) (tri T T F) :=
  have hb : K (tri F T F) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTT_FTF carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.refl meet nest pullF T) (Base6.refl meet
    nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(xxz)` gives `yxy ~ zxx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FTF_TTB (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F T F) (tri T T B) :=
  have hb : K (tri F T F) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FTF_TTB_of_squares carry pullF pullB eFTB eTFB eTBF meet nest (ClosingPairs.squares_of_FTF_BTT carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxy) ~ s5(xxx)` gives `yxy ~ xxx`, which ties the letters -/
theorem mirror_FTF_TTT (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F T F) (tri T T T) :=
  have hb : K (tri F T F) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTT_FTF carry pullF pullB eBTF eFTB eTFB eBFT meet nest (Base6.symm meet nest
    pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.refl meet nest pullF T) (Base6.symm meet
    nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(yxx)` gives `zxy ~ xxy`, which ties the letters -/
theorem mirror_FTB_FTT (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri F (tri
  F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F T B) (tri F T T) :=
  have hb : K (tri B T F) (tri T T F) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTF_BTF carry pullF pullB eFTB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF F) (Base6.refl meet nest pullF T) (tie_BT carry pullF
    pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(zyy)` gives `zxy ~ yyz`, which ties the letters -/
theorem mirror_FTB_BFF (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F T B) (tri B F F) :=
  have hb : K (tri B T F) (tri F F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFB_BTF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm
    meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) ht (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(zyz)` gives `zxy ~ zyz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FTB_BFB (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F T B) (tri B F B) :=
  have hb : K (tri B T F) (tri B F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FTB_BFB_of_squares carry pullF pullB eBFT meet nest (ClosingPairs.squares_of_BFB_BTF carry pullF pullB
    eBTF eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(zyx)` gives `zxy ~ xyz`, which ties the letters -/
theorem mirror_FTB_BFT (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F T B) (tri B F T) :=
  have hb : K (tri B T F) (tri T F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFB_BTF carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) ht (tie_BT carry pullF pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(zzy)` gives `zxy ~ yzz`, which ties the letters -/
theorem mirror_FTB_BBF (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F T B) (tri B B F) :=
  have hb : K (tri B T F) (tri F B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBB_BTF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm
    meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht))
    (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(zzz)` gives `zxy ~ zzz`, which ties the letters -/
theorem mirror_FTB_BBB (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F T B) (tri B B B) :=
  have hb : K (tri B T F) (tri B B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BTF_BBB carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht))
    (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(zzx)` gives `zxy ~ xzz`, hence `yyy ~ zxz`, which gives the pair -/
theorem mirror_FTB_BBT (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F T B) (tri B B T) :=
  have hb : K (tri B T F) (tri T B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FTB_BBT_of_cube carry pullF pullB eBTF eFTB eTFB eBFT eTBF meet nest (ClosingPairs.cube_of_BTF_TBB
    carry pullF pullB eTFB eBFT eTBF eFBT meet nest hb))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(zxy)` gives `zxy ~ yxz`, hence `yzx ~ xzy`, which gives the pair -/
theorem mirror_FTB_BTF (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F T B) (tri B T F) :=
  have hb : K (tri B T F) (tri F T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FTB_BTF_of_turned carry pullF pullB eTFB eBFT meet nest (ClosingPairs.turned_of_FTB_BTF carry pullF
    pullB eTFB eBFT meet nest (Base6.symm meet nest pullF hb)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(zxz)` gives `zxy ~ zxz`, which ties the letters -/
theorem mirror_FTB_BTB (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F T B) (tri B T B) :=
  have hb : K (tri B T F) (tri B T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BTF_BTB carry pullF pullB eBFT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF T) (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(zxx)` gives `zxy ~ xxz`, which ties the letters -/
theorem mirror_FTB_BTT (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F T B) (tri B T T) :=
  have hb : K (tri B T F) (tri T T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTB_BTF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm
    meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF T) (tie_BT carry pullF pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(xyy)` gives `zxy ~ yyx`, hence `yyy ~ zxz`, which gives the pair -/
theorem mirror_FTB_TFF (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F T B) (tri T F F) :=
  have hb : K (tri B T F) (tri F F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FTB_TFF_of_cube carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    (ClosingPairs.cube_of_FFT_BTF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest
    pullF hb)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(xyz)` gives `zxy ~ zyx`, which ties the letters -/
theorem mirror_FTB_TFB (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F T B) (tri T F B) :=
  have hb : K (tri B T F) (tri B F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BTF_BFT carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) ht (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(xyx)` gives `zxy ~ xyx`, which ties the letters -/
theorem mirror_FTB_TFT (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F T B) (tri T F T) :=
  have hb : K (tri B T F) (tri T F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFT_BTF carry pullF pullB eBTF eFTB eTFB eBFT meet nest (Base6.symm meet nest
    pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) ht (tie_BT carry pullF pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(xzy)` gives `zxy ~ yzx`, which ties the letters -/
theorem mirror_FTB_TBF (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F T B) (tri T B F) :=
  have hb : K (tri B T F) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBT_BTF carry pullF pullB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest
    pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.symm meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht)) (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(xzz)` gives `zxy ~ zzx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FTB_TBB (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F T B) (tri T B B) :=
  have hb : K (tri B T F) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FTB_TBB_of_squares carry pullF pullB eFTB eTBF meet nest (ClosingPairs.squares_of_BBT_BTF carry pullF
    pullB eTFB eTBF eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(xzx)` gives `zxy ~ xzx`, which ties the letters -/
theorem mirror_FTB_TBT (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F T B) (tri T B T) :=
  have hb : K (tri B T F) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBT_BTF carry pullF pullB eBTF eFTB eTFB eBFT meet nest (Base6.symm meet nest
    pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.symm meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht)) (tie_BT carry pullF pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(xxy)` gives `zxy ~ yxx`, which ties the letters -/
theorem mirror_FTB_TTF (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F T B) (tri T T F) :=
  have hb : K (tri B T F) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTT_BTF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm
    meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.refl meet nest pullF T) (Base6.trans meet
    nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(xxz)` gives `zxy ~ zxx`, which ties the letters -/
theorem mirror_FTB_TTB (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F T B) (tri T T B) :=
  have hb : K (tri B T F) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BTT_BTF carry pullF pullB eFBT meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.refl meet nest pullF T) (Base6.refl meet
    nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxz) ~ s5(xxx)` gives `zxy ~ xxx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FTB_TTT (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F T B) (tri T T T) :=
  have hb : K (tri B T F) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FTB_TTT_of_squares carry pullF pullB eFTB eTFB meet nest (ClosingPairs.squares_of_BTF_TTT carry pullF
    pullB eBTF eFBT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(zyy)` gives `xxy ~ yyz`, which ties the letters -/
theorem mirror_FTT_BFF (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F T T) (tri B F F) :=
  have hb : K (tri T T F) (tri F F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTF_FFB carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) ht ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(zyz)` gives `xxy ~ zyz`, which ties the letters -/
theorem mirror_FTT_BFB (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F T T) (tri B F B) :=
  have hb : K (tri T T F) (tri B F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTF_BFB carry pullF pullB eBTF eFTB eTFB meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) ht (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(zyx)` gives `xxy ~ xyz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FTT_BFT (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F T T) (tri B F T) :=
  have hb : K (tri T T F) (tri T F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FTT_BFT_of_squares carry pullF pullB eTFB eBFT meet nest (ClosingPairs.squares_of_TFB_TTF carry pullF
    pullB eBTF eFTB eBFT eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(zzy)` gives `xxy ~ yzz`, hence `yzy ~ zyz`, which gives the pair -/
theorem mirror_FTT_BBF (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F T T) (tri B B F) :=
  have hb : K (tri T T F) (tri F B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FTT_BBF_of_braid carry pullF pullB eTFB eBFT eTBF eFBT meet nest (ClosingPairs.braid_of_FBB_TTF carry
    pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest (Base6.symm meet nest pullF hb)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(zzz)` gives `xxy ~ zzz`, which ties the letters -/
theorem mirror_FTT_BBB (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F T T) (tri B B B) :=
  have hb : K (tri T T F) (tri B B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTF_BBB carry pullF pullB eTBF meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht))
    (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(zzx)` gives `xxy ~ xzz`, which ties the letters -/
theorem mirror_FTT_BBT (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F T T) (tri B B T) :=
  have hb : K (tri T T F) (tri T B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTF_TBB carry pullF pullB eBTF eFTB eBFT eTBF meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht))
    (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(zxy)` gives `xxy ~ yxz`, which ties the letters -/
theorem mirror_FTT_BTF (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F T T) (tri B T F) :=
  have hb : K (tri T T F) (tri F T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTF_FTB carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF T) ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(zxz)` gives `xxy ~ zxz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FTT_BTB (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F T T) (tri B T B) :=
  have hb : K (tri T T F) (tri B T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FTT_BTB_of_squares carry pullF pullB eTBF eFBT meet nest (ClosingPairs.squares_of_BTB_TTF carry pullF
    pullB eBTF eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(zxx)` gives `xxy ~ xxz`, which ties the letters -/
theorem mirror_FTT_BTT (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F T T) (tri B T T) :=
  have hb : K (tri T T F) (tri T T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTF_TTB carry pullF pullB eBFT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF T) (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(xyy)` gives `xxy ~ yyx`, which ties the letters -/
theorem mirror_FTT_TFF (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri F T T) (tri T F F) :=
  have hb : K (tri T T F) (tri F F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTF_FFT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) ht ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(xyz)` gives `xxy ~ zyx`, hence `yyy ~ zxz`, which gives the pair -/
theorem mirror_FTT_TFB (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri F T T) (tri T F B) :=
  have hb : K (tri T T F) (tri B F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FTT_TFB_of_cube carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest (ClosingPairs.cube_of_BFT_TTF
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest pullF hb)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(xyx)` gives `xxy ~ xyx`, which ties the letters -/
theorem mirror_FTT_TFT (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri F T T) (tri T F T) :=
  have hb : K (tri T T F) (tri T F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTF_TFT carry pullF pullB eBTF eTFB meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) ht (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(xzy)` gives `xxy ~ yzx`, which ties the letters -/
theorem mirror_FTT_TBF (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri F T T) (tri T B F) :=
  have hb : K (tri T T F) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTF_FBT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.symm meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht)) ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(xzz)` gives `xxy ~ zzx`, which ties the letters -/
theorem mirror_FTT_TBB (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri F T T) (tri T B B) :=
  have hb : K (tri T T F) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTF_BBT carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.symm meet nest pullF (tie_BT carry pullF
    pullB eBTF meet nest ht)) (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(xzx)` gives `xxy ~ xzx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FTT_TBT (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri F T T) (tri T B T) :=
  have hb : K (tri T T F) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FTT_TBT_of_squares carry pullF pullB eFTB eTBF meet nest (ClosingPairs.squares_of_TBT_TTF carry pullF
    pullB eTFB eBFT eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(xxy)` gives `xxy ~ yxx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_FTT_TTF (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri F T T) (tri T T F) :=
  have hb : K (tri T T F) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.FTT_TTF_of_squares carry pullF pullB eTFB meet nest (ClosingPairs.squares_of_FTT_TTF carry pullF pullB
    eFTB eBFT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(xxz)` gives `xxy ~ zxx`, which ties the letters -/
theorem mirror_FTT_TTB (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri F T T) (tri T T B) :=
  have hb : K (tri T T F) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTF_BTT carry pullF pullB eBTF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.refl meet nest pullF T) (Base6.symm meet
    nest pullF (tie_BT carry pullF pullB eBTF meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(yxx) ~ s5(xxx)` gives `xxy ~ xxx`, which ties the letters -/
theorem mirror_FTT_TTT (h : K (tri (tri F (tri F F F) F) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri F T T) (tri T T T) :=
  have hb : K (tri T T F) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTT_TTF carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF ht) (Base6.refl meet nest pullF T) (Base6.refl meet
    nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyy) ~ s5(zyz)` gives `yyz ~ zyz`, which ties the letters -/
theorem mirror_BFF_BFB (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri B F F) (tri B F B) :=
  have hb : K (tri F F B) (tri B F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFB_BFB carry pullF pullB eBFT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.refl meet nest pullF F) (Base6.symm meet
    nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyy) ~ s5(zyx)` gives `yyz ~ xyz`, which ties the letters -/
theorem mirror_BFF_BFT (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri B F F) (tri B F T) :=
  have hb : K (tri F F B) (tri T F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFB_FFB carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.refl meet nest pullF F) (Base6.symm meet
    nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyy) ~ s5(zzy)` gives `yyz ~ yzz`, which ties the letters -/
theorem mirror_BFF_BBF (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri B F F) (tri B B F) :=
  have hb : K (tri F F B) (tri F B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFB_FBB carry pullF pullB eTFB meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyy) ~ s5(zzz)` gives `yyz ~ zzz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BFF_BBB (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri B F F) (tri B B B) :=
  have hb : K (tri F F B) (tri B B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BFF_BBB_of_squares carry pullF pullB meet nest (ClosingPairs.squares_of_FFB_BBB carry pullF pullB meet
    nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyy) ~ s5(zzx)` gives `yyz ~ xzz`, which ties the letters -/
theorem mirror_BFF_BBT (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri B F F) (tri B B T) :=
  have hb : K (tri F F B) (tri T B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBB_FFB carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm
    meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyy) ~ s5(zxy)` gives `yyz ~ yxz`, which ties the letters -/
theorem mirror_BFF_BTF (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri B F F) (tri B T F) :=
  have hb : K (tri F F B) (tri F T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTB_FFB carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.symm meet nest pullF ht) (Base6.refl meet
    nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyy) ~ s5(zxz)` gives `yyz ~ zxz`, which ties the letters -/
theorem mirror_BFF_BTB (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri B F F) (tri B T B) :=
  have hb : K (tri F F B) (tri B T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFB_BTB carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.symm meet nest pullF ht) (Base6.symm meet
    nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyy) ~ s5(zxx)` gives `yyz ~ xxz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BFF_BTT (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri B F F) (tri B T T) :=
  have hb : K (tri F F B) (tri T T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BFF_BTT_of_squares carry pullF pullB eTFB meet nest (ClosingPairs.squares_of_FFB_TTB carry pullF pullB
    eBFT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyy) ~ s5(xyy)` gives `yyz ~ yyx`, which ties the letters -/
theorem mirror_BFF_TFF (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri B F F) (tri T F F) :=
  have hb : K (tri F F B) (tri F F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFT_FFB carry pullF pullB eBTF meet nest (Base6.symm meet nest pullF
    hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.refl meet nest pullF F)
    (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyy) ~ s5(xyz)` gives `yyz ~ zyx`, which ties the letters -/
theorem mirror_BFF_TFB (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri B F F) (tri T F B) :=
  have hb : K (tri F F B) (tri B F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFB_BFT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.refl meet nest pullF F)
    (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyy) ~ s5(xyx)` gives `yyz ~ xyx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BFF_TFT (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri B F F) (tri T F T) :=
  have hb : K (tri F F B) (tri T F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BFF_TFT_of_squares carry pullF pullB eBTF eTFB meet nest (ClosingPairs.squares_of_FFB_TFT carry pullF
    pullB eBTF eFTB eTFB eTBF eFBT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyy) ~ s5(xzy)` gives `yyz ~ yzx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BFF_TBF (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri B F F) (tri T B F) :=
  have hb : K (tri F F B) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BFF_TBF_of_squares carry pullF pullB eTBF meet nest (ClosingPairs.squares_of_FFB_FBT carry pullF pullB
    eBTF eTFB eBFT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyy) ~ s5(xzz)` gives `yyz ~ zzx`, which ties the letters -/
theorem mirror_BFF_TBB (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri B F F) (tri T B B) :=
  have hb : K (tri F F B) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFB_BBT carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF
    (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF
    (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyy) ~ s5(xzx)` gives `yyz ~ xzx`, which ties the letters -/
theorem mirror_BFF_TBT (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri B F F) (tri T B T) :=
  have hb : K (tri F F B) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBT_FFB carry pullF pullB eTFB eBFT eFBT meet nest (Base6.symm meet nest pullF
    hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF
    (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyy) ~ s5(xxy)` gives `yyz ~ yxx`, which ties the letters -/
theorem mirror_BFF_TTF (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri B F F) (tri T T F) :=
  have hb : K (tri F F B) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTT_FFB carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF ht)
    (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyy) ~ s5(xxz)` gives `yyz ~ zxx`, hence `yzy ~ zyz`, which gives the pair -/
theorem mirror_BFF_TTB (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri B F F) (tri T T B) :=
  have hb : K (tri F F B) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BFF_TTB_of_braid carry pullF pullB eBTF eFTB eTBF eFBT meet nest (ClosingPairs.braid_of_FFB_BTT carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF meet nest hb))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyy) ~ s5(xxx)` gives `yyz ~ xxx`, which ties the letters -/
theorem mirror_BFF_TTT (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri B F F) (tri T T T) :=
  have hb : K (tri F F B) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTT_FFB carry pullF pullB eFTB eTFB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF ht)
    (Base6.symm meet nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyz) ~ s5(zyx)` gives `zyz ~ xyz`, which ties the letters -/
theorem mirror_BFB_BFT (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri B F B) (tri B F T) :=
  have hb : K (tri B F B) (tri T F B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFB_BFB carry pullF pullB eFTB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.refl meet nest pullF F) (tie_BT carry pullF
    pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyz) ~ s5(zzy)` gives `zyz ~ yzz`, which ties the letters -/
theorem mirror_BFB_BBF (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri B F B) (tri B B F) :=
  have hb : K (tri B F B) (tri F B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBB_BFB carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.trans meet nest pullF (tie_BT carry pullF pullB
    eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyz) ~ s5(zzz)` gives `zyz ~ zzz`, which ties the letters -/
theorem mirror_BFB_BBB (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri B F B) (tri B B B) :=
  have hb : K (tri B F B) (tri B B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BFB_BBB carry pullF pullB eTBF meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyz) ~ s5(zzx)` gives `zyz ~ xzz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BFB_BBT (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri B F B) (tri B B T) :=
  have hb : K (tri B F B) (tri T B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BFB_BBT_of_squares carry pullF pullB eTBF eFBT meet nest (ClosingPairs.squares_of_BFB_TBB carry pullF
    pullB eFTB eBFT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyz) ~ s5(zxy)` gives `zyz ~ yxz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BFB_BTF (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri B F B) (tri B T F) :=
  have hb : K (tri B F B) (tri F T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BFB_BTF_of_squares carry pullF pullB eTFB eTBF meet nest (ClosingPairs.squares_of_FTB_BFB carry pullF
    pullB eFTB eTBF eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyz) ~ s5(zxz)` gives `zyz ~ zxz`, which ties the letters -/
theorem mirror_BFB_BTB (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri B F B) (tri B T B) :=
  have hb : K (tri B F B) (tri B T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BTB_BFB carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.symm meet nest pullF ht) (Base6.refl meet
    nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyz) ~ s5(zxx)` gives `zyz ~ xxz`, which ties the letters -/
theorem mirror_BFB_BTT (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri B F B) (tri B T T) :=
  have hb : K (tri B F B) (tri T T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTB_BFB carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm
    meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.symm meet nest pullF ht) (tie_BT carry
    pullF pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyz) ~ s5(xyy)` gives `zyz ~ yyx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BFB_TFF (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri B F B) (tri T F F) :=
  have hb : K (tri B F B) (tri F F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BFB_TFF_of_squares carry pullF pullB eTBF meet nest (ClosingPairs.squares_of_FFT_BFB carry pullF pullB
    eBTF eFTB eBFT eTBF eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyz) ~ s5(xyz)` gives `zyz ~ zyx`, which ties the letters -/
theorem mirror_BFB_TFB (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri B F B) (tri T F B) :=
  have hb : K (tri B F B) (tri B F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BFT_BFB carry pullF pullB eBTF meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.refl meet nest pullF F)
    (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyz) ~ s5(xyx)` gives `zyz ~ xyx`, which is the pair itself -/
theorem mirror_BFB_TFT (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri B F B) (tri T F T) :=
  (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.lam_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyz) ~ s5(xzy)` gives `zyz ~ yzx`, which ties the letters -/
theorem mirror_BFB_TBF (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri B F B) (tri T B F) :=
  have hb : K (tri B F B) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBT_BFB carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF
    (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.trans meet nest pullF
    (tie_BT carry pullF pullB eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyz) ~ s5(xzz)` gives `zyz ~ zzx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BFB_TBB (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri B F B) (tri T B B) :=
  have hb : K (tri B F B) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BFB_TBB_of_squares carry pullF pullB eTBF meet nest (ClosingPairs.squares_of_BFB_BBT carry pullF pullB
    eBTF eTFB eFBT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyz) ~ s5(xzx)` gives `zyz ~ xzx`, which ties the letters -/
theorem mirror_BFB_TBT (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri B F B) (tri T B T) :=
  have hb : K (tri B F B) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBT_BFB carry pullF pullB eTFB eTBF eFBT meet nest (Base6.symm meet nest
    pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF
    (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (tie_BT carry pullF pullB eBTF meet
    nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyz) ~ s5(xxy)` gives `zyz ~ yxx`, which ties the letters -/
theorem mirror_BFB_TTF (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri B F B) (tri T T F) :=
  have hb : K (tri B F B) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTT_BFB carry pullF pullB eBTF eFTB eBFT eTBF meet nest (Base6.symm meet nest
    pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF ht)
    (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyz) ~ s5(xxz)` gives `zyz ~ zxx`, which ties the letters -/
theorem mirror_BFB_TTB (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri B F B) (tri T T B) :=
  have hb : K (tri B F B) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BTT_BFB carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF ht)
    (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyz) ~ s5(xxx)` gives `zyz ~ xxx`, hence `yyy ~ zxz`, which gives the pair -/
theorem mirror_BFB_TTT (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri B F B) (tri T T T) :=
  have hb : K (tri B F B) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BFB_TTT_of_cube carry pullF pullB eTBF eFBT meet nest (ClosingPairs.cube_of_BFB_TTT carry pullF pullB
    eTBF eFBT meet nest hb))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyx) ~ s5(zzy)` gives `xyz ~ yzz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BFT_BBF (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri B F T) (tri B B F) :=
  have hb : K (tri T F B) (tri F B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BFT_BBF_of_squares carry pullF pullB eBFT meet nest (ClosingPairs.squares_of_FBB_TFB carry pullF pullB
    eBTF eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyx) ~ s5(zzz)` gives `xyz ~ zzz`, which ties the letters -/
theorem mirror_BFT_BBB (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri B F T) (tri B B B) :=
  have hb : K (tri T F B) (tri B B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFB_BBB carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF
    meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyx) ~ s5(zzx)` gives `xyz ~ xzz`, which ties the letters -/
theorem mirror_BFT_BBT (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri B F T) (tri B B T) :=
  have hb : K (tri T F B) (tri T B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFB_TBB carry pullF pullB eBFT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyx) ~ s5(zxy)` gives `xyz ~ yxz`, which ties the letters -/
theorem mirror_BFT_BTF (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri B F T) (tri B T F) :=
  have hb : K (tri T F B) (tri F T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFB_FTB carry pullF pullB eBTF eTFB eBFT eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.symm meet nest pullF ht) ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyx) ~ s5(zxz)` gives `xyz ~ zxz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BFT_BTB (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri B F T) (tri B T B) :=
  have hb : K (tri T F B) (tri B T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BFT_BTB_of_squares carry pullF pullB eFTB eTBF eFBT meet nest (ClosingPairs.squares_of_BTB_TFB carry
    pullF pullB eTFB eTBF eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyx) ~ s5(zxx)` gives `xyz ~ xxz`, which ties the letters -/
theorem mirror_BFT_BTT (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri B F T) (tri B T T) :=
  have hb : K (tri T F B) (tri T T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTB_TFB carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.symm meet nest pullF ht) (Base6.refl meet
    nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyx) ~ s5(xyy)` gives `xyz ~ yyx`, which ties the letters -/
theorem mirror_BFT_TFF (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri B F T) (tri T F F) :=
  have hb : K (tri T F B) (tri F F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFB_FFT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.refl meet nest pullF F) ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyx) ~ s5(xyz)` gives `xyz ~ zyx`, hence `yzx ~ xzy`, which gives the pair -/
theorem mirror_BFT_TFB (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri B F T) (tri T F B) :=
  have hb : K (tri T F B) (tri B F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BFT_TFB_of_turned carry pullF pullB eBTF eFTB meet nest (ClosingPairs.turned_of_BFT_TFB carry pullF
    pullB eBTF eFTB meet nest (Base6.symm meet nest pullF hb)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyx) ~ s5(xyx)` gives `xyz ~ xyx`, which ties the letters -/
theorem mirror_BFT_TFT (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri B F T) (tri T F T) :=
  have hb : K (tri T F B) (tri T F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFT_TFB carry pullF pullB eBTF meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.refl meet nest pullF F)
    (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyx) ~ s5(xzy)` gives `xyz ~ yzx`, which ties the letters -/
theorem mirror_BFT_TBF (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri B F T) (tri T B F) :=
  have hb : K (tri T F B) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFB_FBT carry pullF pullB eBTF eFTB eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF
    (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyx) ~ s5(xzz)` gives `xyz ~ zzx`, which ties the letters -/
theorem mirror_BFT_TBB (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri B F T) (tri T B B) :=
  have hb : K (tri T F B) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFB_BBT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF
    (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF (tie_BT
    carry pullF pullB eBTF meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyx) ~ s5(xzx)` gives `xyz ~ xzx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BFT_TBT (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri B F T) (tri T B T) :=
  have hb : K (tri T F B) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BFT_TBT_of_squares carry pullF pullB eTBF meet nest (ClosingPairs.squares_of_TFB_TBT carry pullF pullB
    eBTF eTFB eFBT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyx) ~ s5(xxy)` gives `xyz ~ yxx`, hence `yyy ~ zxz`, which gives the pair -/
theorem mirror_BFT_TTF (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri B F T) (tri T T F) :=
  have hb : K (tri T F B) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BFT_TTF_of_cube carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest (ClosingPairs.cube_of_FTT_TFB
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest pullF hb)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyx) ~ s5(xxz)` gives `xyz ~ zxx`, which ties the letters -/
theorem mirror_BFT_TTB (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri B F T) (tri T T B) :=
  have hb : K (tri T F B) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFB_BTT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF ht)
    (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zyx) ~ s5(xxx)` gives `xyz ~ xxx`, which ties the letters -/
theorem mirror_BFT_TTT (h : K (tri (tri B (tri B B B) B) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri B F T) (tri T T T) :=
  have hb : K (tri T F B) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTT_TFB carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF ht)
    (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzy) ~ s5(zzz)` gives `yzz ~ zzz`, which ties the letters -/
theorem mirror_BBF_BBB (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri B B F) (tri B B B) :=
  have hb : K (tri F B B) (tri B B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBB_BBB carry pullF pullB eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.refl meet nest pullF B) (Base6.symm meet
    nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzy) ~ s5(zzx)` gives `yzz ~ xzz`, which ties the letters -/
theorem mirror_BBF_BBT (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri B B F) (tri B B T) :=
  have hb : K (tri F B B) (tri T B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBB_FBB carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.refl meet nest pullF B) (Base6.symm meet
    nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzy) ~ s5(zxy)` gives `yzz ~ yxz`, which ties the letters -/
theorem mirror_BBF_BTF (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri B B F) (tri B T F) :=
  have hb : K (tri F B B) (tri F T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTB_FBB carry pullF pullB eBTF meet nest (Base6.symm meet nest pullF
    hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzy) ~ s5(zxz)` gives `yzz ~ zxz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BBF_BTB (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri B B F) (tri B T B) :=
  have hb : K (tri F B B) (tri B T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BBF_BTB_of_squares carry pullF pullB eTBF meet nest (ClosingPairs.squares_of_FBB_BTB carry pullF pullB
    eBTF eTFB eFBT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzy) ~ s5(zxx)` gives `yzz ~ xxz`, which ties the letters -/
theorem mirror_BBF_BTT (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri B B F) (tri B T T) :=
  have hb : K (tri F B B) (tri T T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTB_FBB carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm
    meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.symm meet nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzy) ~ s5(xyy)` gives `yzz ~ yyx`, which ties the letters -/
theorem mirror_BBF_TFF (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri B B F) (tri T F F) :=
  have hb : K (tri F B B) (tri F F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFT_FBB carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.trans meet nest pullF (tie_BT
    carry pullF pullB eBTF meet nest ht) ht) (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzy) ~ s5(xyz)` gives `yzz ~ zyx`, hence `yyy ~ zxz`, which gives the pair -/
theorem mirror_BBF_TFB (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri B B F) (tri T F B) :=
  have hb : K (tri F B B) (tri B F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BBF_TFB_of_cube carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest (ClosingPairs.cube_of_FBB_BFT
    carry pullF pullB eBTF eFTB eTBF eFBT meet nest hb))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzy) ~ s5(xyx)` gives `yzz ~ xyx`, which ties the letters -/
theorem mirror_BBF_TFT (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri B B F) (tri T F T) :=
  have hb : K (tri F B B) (tri T F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFT_FBB carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.trans meet nest pullF (tie_BT
    carry pullF pullB eBTF meet nest ht) ht) (Base6.symm meet nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzy) ~ s5(xzy)` gives `yzz ~ yzx`, which ties the letters -/
theorem mirror_BBF_TBF (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri B B F) (tri T B F) :=
  have hb : K (tri F B B) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBT_FBB carry pullF pullB eBTF meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.refl meet nest pullF B)
    (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzy) ~ s5(xzz)` gives `yzz ~ zzx`, which ties the letters -/
theorem mirror_BBF_TBB (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri B B F) (tri T B B) :=
  have hb : K (tri F B B) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBB_BBT carry pullF pullB eBTF eTFB meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.refl meet nest pullF B)
    (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzy) ~ s5(xzx)` gives `yzz ~ xzx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BBF_TBT (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri B B F) (tri T B T) :=
  have hb : K (tri F B B) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BBF_TBT_of_squares carry pullF pullB eBTF eTBF meet nest (ClosingPairs.squares_of_FBB_TBT carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzy) ~ s5(xxy)` gives `yzz ~ yxx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BBF_TTF (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri B B F) (tri T T F) :=
  have hb : K (tri F B B) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BBF_TTF_of_squares carry pullF pullB eTBF meet nest (ClosingPairs.squares_of_FBB_FTT carry pullF pullB
    eFBT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzy) ~ s5(xxz)` gives `yzz ~ zxx`, which ties the letters -/
theorem mirror_BBF_TTB (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri B B F) (tri T T B) :=
  have hb : K (tri F B B) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBB_BTT carry pullF pullB eBTF eTFB eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (tie_BT carry pullF pullB eBTF meet
    nest ht) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht)
    ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzy) ~ s5(xxx)` gives `yzz ~ xxx`, which ties the letters -/
theorem mirror_BBF_TTT (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri B B F) (tri T T T) :=
  have hb : K (tri F B B) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTT_FBB carry pullF pullB eFTB eFBT meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (tie_BT carry pullF pullB eBTF meet
    nest ht) (Base6.symm meet nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzz) ~ s5(zzx)` gives `zzz ~ xzz`, which ties the letters -/
theorem mirror_BBB_BBT (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri B B B) (tri B B T) :=
  have hb : K (tri B B B) (tri T B B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBB_BBB carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.refl meet nest pullF B) (tie_BT carry pullF
    pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzz) ~ s5(zxy)` gives `zzz ~ yxz`, which ties the letters -/
theorem mirror_BBB_BTF (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri B B B) (tri B T F) :=
  have hb : K (tri B B B) (tri F T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTB_BBB carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzz) ~ s5(zxz)` gives `zzz ~ zxz`, which ties the letters -/
theorem mirror_BBB_BTB (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri B B B) (tri B T B) :=
  have hb : K (tri B B B) (tri B T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BTB_BBB carry pullF pullB eFBT meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzz) ~ s5(zxx)` gives `zzz ~ xxz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BBB_BTT (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri B B B) (tri B T T) :=
  have hb : K (tri B B B) (tri T T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BBB_BTT_of_squares carry pullF pullB eTBF meet nest (ClosingPairs.squares_of_BBB_TTB carry pullF pullB
    eFBT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzz) ~ s5(xyy)` gives `zzz ~ yyx`, which ties the letters -/
theorem mirror_BBB_TFF (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri B B B) (tri T F F) :=
  have hb : K (tri B B B) (tri F F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFT_BBB carry pullF pullB eFBT meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.trans meet nest pullF (tie_BT
    carry pullF pullB eBTF meet nest ht) ht) (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht)
    ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzz) ~ s5(xyz)` gives `zzz ~ zyx`, which ties the letters -/
theorem mirror_BBB_TFB (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri B B B) (tri T F B) :=
  have hb : K (tri B B B) (tri B F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BFT_BBB carry pullF pullB eFTB eTFB eTBF eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.trans meet nest pullF (tie_BT
    carry pullF pullB eBTF meet nest ht) ht) (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzz) ~ s5(xyx)` gives `zzz ~ xyx`, hence `yyy ~ zxz`, which gives the pair -/
theorem mirror_BBB_TFT (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri B B B) (tri T F T) :=
  have hb : K (tri B B B) (tri T F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BBB_TFT_of_cube carry pullF pullB eBTF eFTB eTFB eBFT meet nest (ClosingPairs.cube_of_BBB_TFT carry
    pullF pullB eTFB eBFT eTBF eFBT meet nest hb))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzz) ~ s5(xzy)` gives `zzz ~ yzx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BBB_TBF (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri B B B) (tri T B F) :=
  have hb : K (tri B B B) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BBB_TBF_of_squares carry pullF pullB eTBF meet nest (ClosingPairs.squares_of_FBT_BBB carry pullF pullB
    eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzz) ~ s5(xzz)` gives `zzz ~ zzx`, which ties the letters -/
theorem mirror_BBB_TBB (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri B B B) (tri T B B) :=
  have hb : K (tri B B B) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BBT_BBB carry pullF pullB eFBT meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.refl meet nest pullF B)
    (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzz) ~ s5(xzx)` gives `zzz ~ xzx`, which ties the letters -/
theorem mirror_BBB_TBT (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri B B B) (tri T B T) :=
  have hb : K (tri B B B) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBT_BBB carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.refl meet nest pullF B)
    (tie_BT carry pullF pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzz) ~ s5(xxy)` gives `zzz ~ yxx`, which ties the letters -/
theorem mirror_BBB_TTF (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri B B B) (tri T T F) :=
  have hb : K (tri B B B) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTT_BBB carry pullF pullB eFBT meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (tie_BT carry pullF pullB eBTF meet
    nest ht) (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzz) ~ s5(xxz)` gives `zzz ~ zxx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BBB_TTB (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri B B B) (tri T T B) :=
  have hb : K (tri B B B) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BBB_TTB_of_squares carry pullF pullB eTBF meet nest (ClosingPairs.squares_of_BBB_BTT carry pullF pullB
    eFBT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzz) ~ s5(xxx)` gives `zzz ~ xxx`, which ties the letters -/
theorem mirror_BBB_TTT (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri B B B) (tri T T T) :=
  have hb : K (tri B B B) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTT_BBB carry pullF pullB eFBT meet nest (Base6.symm meet nest pullF
    hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (tie_BT carry pullF pullB eBTF meet
    nest ht) (tie_BT carry pullF pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzx) ~ s5(zxy)` gives `xzz ~ yxz`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BBT_BTF (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri B B T) (tri B T F) :=
  have hb : K (tri T B B) (tri F T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BBT_BTF_of_squares carry pullF pullB eBTF eTBF meet nest (ClosingPairs.squares_of_FTB_TBB carry pullF
    pullB eBFT eTBF eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzx) ~ s5(zxz)` gives `xzz ~ zxz`, which ties the letters -/
theorem mirror_BBT_BTB (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri B B T) (tri B T B) :=
  have hb : K (tri T B B) (tri B T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBB_BTB carry pullF pullB eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzx) ~ s5(zxx)` gives `xzz ~ xxz`, which ties the letters -/
theorem mirror_BBT_BTT (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri B B T) (tri B T T) :=
  have hb : K (tri T B B) (tri T T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTB_TBB carry pullF pullB eFTB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzx) ~ s5(xyy)` gives `xzz ~ yyx`, hence `yzy ~ zyz`, which gives the pair -/
theorem mirror_BBT_TFF (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri B B T) (tri T F F) :=
  have hb : K (tri T B B) (tri F F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BBT_TFF_of_braid carry pullF pullB eBTF eFTB eTBF eFBT meet nest (ClosingPairs.braid_of_FFT_TBB carry
    pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest pullF hb)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzx) ~ s5(xyz)` gives `xzz ~ zyx`, which ties the letters -/
theorem mirror_BBT_TFB (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri B B T) (tri T F B) :=
  have hb : K (tri T B B) (tri B F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBB_BFT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.trans meet nest pullF (tie_BT
    carry pullF pullB eBTF meet nest ht) ht) (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF meet nest
    ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzx) ~ s5(xyx)` gives `xzz ~ xyx`, which ties the letters -/
theorem mirror_BBT_TFT (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri B B T) (tri T F T) :=
  have hb : K (tri T B B) (tri T F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFT_TBB carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.trans meet nest pullF (tie_BT
    carry pullF pullB eBTF meet nest ht) ht) (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzx) ~ s5(xzy)` gives `xzz ~ yzx`, which ties the letters -/
theorem mirror_BBT_TBF (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri B B T) (tri T B F) :=
  have hb : K (tri T B B) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBB_FBT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.refl meet nest pullF B) ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzx) ~ s5(xzz)` gives `xzz ~ zzx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BBT_TBB (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri B B T) (tri T B B) :=
  have hb : K (tri T B B) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BBT_TBB_of_squares carry pullF pullB eTBF meet nest (ClosingPairs.squares_of_BBT_TBB carry pullF pullB
    eFTB eTBF eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzx) ~ s5(xzx)` gives `xzz ~ xzx`, which ties the letters -/
theorem mirror_BBT_TBT (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri B B T) (tri T B T) :=
  have hb : K (tri T B B) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBT_TBB carry pullF pullB eBTF meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.refl meet nest pullF B)
    (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzx) ~ s5(xxy)` gives `xzz ~ yxx`, which ties the letters -/
theorem mirror_BBT_TTF (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri B B T) (tri T T F) :=
  have hb : K (tri T B B) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBB_FTT carry pullF pullB eBTF eFTB eBFT eTBF meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (tie_BT carry pullF pullB eBTF meet
    nest ht) ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzx) ~ s5(xxz)` gives `xzz ~ zxx`, which ties the letters -/
theorem mirror_BBT_TTB (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri B B T) (tri T T B) :=
  have hb : K (tri T B B) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBB_BTT carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (tie_BT carry pullF pullB eBTF meet
    nest ht) (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zzx) ~ s5(xxx)` gives `xzz ~ xxx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BBT_TTT (h : K (tri (tri B (tri B B B) B) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri B B T) (tri T T T) :=
  have hb : K (tri T B B) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BBT_TTT_of_squares carry pullF pullB eTBF meet nest (ClosingPairs.squares_of_TBB_TTT carry pullF pullB
    eFBT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxy) ~ s5(zxz)` gives `yxz ~ zxz`, which ties the letters -/
theorem mirror_BTF_BTB (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri B T F) (tri B T B) :=
  have hb : K (tri F T B) (tri B T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTB_BTB carry pullF pullB eTFB meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.refl meet nest pullF T) (Base6.symm meet
    nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxy) ~ s5(zxx)` gives `yxz ~ xxz`, which ties the letters -/
theorem mirror_BTF_BTT (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri B T F) (tri B T T) :=
  have hb : K (tri F T B) (tri T T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTB_FTB carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.refl meet nest pullF T) (Base6.symm meet
    nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxy) ~ s5(xyy)` gives `yxz ~ yyx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BTF_TFF (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri B T F) (tri T F F) :=
  have hb : K (tri F T B) (tri F F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BTF_TFF_of_squares carry pullF pullB eBTF eTFB meet nest (ClosingPairs.squares_of_FFT_FTB carry pullF
    pullB eTFB eBFT eTBF meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxy) ~ s5(xyz)` gives `yxz ~ zyx`, which ties the letters -/
theorem mirror_BTF_TFB (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri B T F) (tri T F B) :=
  have hb : K (tri F T B) (tri B F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTB_BFT carry pullF pullB eBTF eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) ht (Base6.symm meet nest pullF
    (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxy) ~ s5(xyx)` gives `yxz ~ xyx`, which ties the letters -/
theorem mirror_BTF_TFT (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri B T F) (tri T F T) :=
  have hb : K (tri F T B) (tri T F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFT_FTB carry pullF pullB eBTF eFTB eTBF eFBT meet nest (Base6.symm meet nest
    pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) ht (Base6.symm meet nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxy) ~ s5(xzy)` gives `yxz ~ yzx`, which ties the letters -/
theorem mirror_BTF_TBF (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri B T F) (tri T B F) :=
  have hb : K (tri F T B) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTB_FBT carry pullF pullB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF (tie_BT
    carry pullF pullB eBTF meet nest ht)) (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxy) ~ s5(xzz)` gives `yxz ~ zzx`, hence `yyy ~ zxz`, which gives the pair -/
theorem mirror_BTF_TBB (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri B T F) (tri T B B) :=
  have hb : K (tri F T B) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BTF_TBB_of_cube carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest (ClosingPairs.cube_of_FTB_BBT
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxy) ~ s5(xzx)` gives `yxz ~ xzx`, which ties the letters -/
theorem mirror_BTF_TBT (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri B T F) (tri T B T) :=
  have hb : K (tri F T B) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBT_FTB carry pullF pullB eBTF eFTB eTBF eFBT meet nest (Base6.symm meet nest
    pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF (tie_BT
    carry pullF pullB eBTF meet nest ht)) (Base6.symm meet nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxy) ~ s5(xxy)` gives `yxz ~ yxx`, which ties the letters -/
theorem mirror_BTF_TTF (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri B T F) (tri T T F) :=
  have hb : K (tri F T B) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTT_FTB carry pullF pullB eBTF meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.refl meet nest pullF T)
    (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxy) ~ s5(xxz)` gives `yxz ~ zxx`, which ties the letters -/
theorem mirror_BTF_TTB (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri B T F) (tri T T B) :=
  have hb : K (tri F T B) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTB_BTT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.refl meet nest pullF T)
    (Base6.symm meet nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxy) ~ s5(xxx)` gives `yxz ~ xxx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BTF_TTT (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri B T F) (tri T T T) :=
  have hb : K (tri F T B) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BTF_TTT_of_squares carry pullF pullB eBTF eTBF meet nest (ClosingPairs.squares_of_FTB_TTT carry pullF
    pullB eFTB eBFT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxz) ~ s5(zxx)` gives `zxz ~ xxz`, which ties the letters -/
theorem mirror_BTB_BTT (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri B (tri
  B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri B T B) (tri B T T) :=
  have hb : K (tri B T B) (tri T T B) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTB_BTB carry pullF pullB eBTF meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF B) (Base6.refl meet nest pullF T) (tie_BT carry pullF
    pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxz) ~ s5(xyy)` gives `zxz ~ yyx`, which ties the letters -/
theorem mirror_BTB_TFF (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri B T B) (tri T F F) :=
  have hb : K (tri B T B) (tri F F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFT_BTB carry pullF pullB eFTB eTFB eBFT meet nest (Base6.symm meet nest pullF
    hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) ht (Base6.trans meet nest pullF
    (tie_BT carry pullF pullB eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxz) ~ s5(xyz)` gives `zxz ~ zyx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BTB_TFB (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri B T B) (tri T F B) :=
  have hb : K (tri B T B) (tri B F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BTB_TFB_of_squares carry pullF pullB eBTF eTBF meet nest (ClosingPairs.squares_of_BFT_BTB carry pullF
    pullB eBFT eTBF eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxz) ~ s5(xyx)` gives `zxz ~ xyx`, which ties the letters -/
theorem mirror_BTB_TFT (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri B T B) (tri T F T) :=
  have hb : K (tri B T B) (tri T F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFT_BTB carry pullF pullB eBTF eFTB eBFT meet nest (Base6.symm meet nest
    pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) ht (tie_BT carry pullF pullB eBTF
    meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxz) ~ s5(xzy)` gives `zxz ~ yzx`, which ties the letters -/
theorem mirror_BTB_TBF (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri B T B) (tri T B F) :=
  have hb : K (tri B T B) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBT_BTB carry pullF pullB eBTF eFTB eTBF eFBT meet nest (Base6.symm meet nest
    pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF (tie_BT
    carry pullF pullB eBTF meet nest ht)) (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht)
    ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxz) ~ s5(xzz)` gives `zxz ~ zzx`, which ties the letters -/
theorem mirror_BTB_TBB (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri B T B) (tri T B B) :=
  have hb : K (tri B T B) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BTB_BBT carry pullF pullB eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF (tie_BT
    carry pullF pullB eBTF meet nest ht)) (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxz) ~ s5(xzx)` gives `zxz ~ xzx`, hence `yzy ~ zyz`, which gives the pair -/
theorem mirror_BTB_TBT (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri B T B) (tri T B T) :=
  have hb : K (tri B T B) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BTB_TBT_of_braid carry pullF pullB eTBF meet nest (ClosingPairs.braid_of_BTB_TBT carry pullF pullB
    eFBT meet nest hb))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxz) ~ s5(xxy)` gives `zxz ~ yxx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BTB_TTF (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri B T B) (tri T T F) :=
  have hb : K (tri B T B) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BTB_TTF_of_squares carry pullF pullB eBTF eTFB eTBF meet nest (ClosingPairs.squares_of_FTT_BTB carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxz) ~ s5(xxz)` gives `zxz ~ zxx`, which ties the letters -/
theorem mirror_BTB_TTB (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri B T B) (tri T T B) :=
  have hb : K (tri B T B) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BTT_BTB carry pullF pullB eFTB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.refl meet nest pullF T)
    (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxz) ~ s5(xxx)` gives `zxz ~ xxx`, which ties the letters -/
theorem mirror_BTB_TTT (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri B T B) (tri T T T) :=
  have hb : K (tri B T B) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTT_BTB carry pullF pullB eBTF eFTB eTBF eFBT meet nest (Base6.symm meet nest
    pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.refl meet nest pullF T)
    (tie_BT carry pullF pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxx) ~ s5(xyy)` gives `xxz ~ yyx`, which ties the letters -/
theorem mirror_BTT_TFF (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F))) :
    K (tri B T T) (tri T F F) :=
  have hb : K (tri T T B) (tri F F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTB_FFT carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) ht ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxx) ~ s5(xyz)` gives `xxz ~ zyx`, which ties the letters -/
theorem mirror_BTT_TFB (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri B T T) (tri T F B) :=
  have hb : K (tri T T B) (tri B F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTB_BFT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) ht (Base6.symm meet nest pullF
    (tie_BT carry pullF pullB eBTF meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxx) ~ s5(xyx)` gives `xxz ~ xyx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BTT_TFT (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri B T T) (tri T F T) :=
  have hb : K (tri T T B) (tri T F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BTT_TFT_of_squares carry pullF pullB eBTF eTFB meet nest (ClosingPairs.squares_of_TFT_TTB carry pullF
    pullB eBFT eTBF eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxx) ~ s5(xzy)` gives `xxz ~ yzx`, hence `yyy ~ zxz`, which gives the pair -/
theorem mirror_BTT_TBF (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri B T T) (tri T B F) :=
  have hb : K (tri T T B) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BTT_TBF_of_cube carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
    (ClosingPairs.cube_of_FBT_TTB carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm meet nest
    pullF hb)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxx) ~ s5(xzz)` gives `xxz ~ zzx`, which ties the letters -/
theorem mirror_BTT_TBB (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri B T T) (tri T B B) :=
  have hb : K (tri T T B) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTB_BBT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF (tie_BT
    carry pullF pullB eBTF meet nest ht)) (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxx) ~ s5(xzx)` gives `xxz ~ xzx`, which ties the letters -/
theorem mirror_BTT_TBT (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri B T T) (tri T B T) :=
  have hb : K (tri T T B) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTB_TBT carry pullF pullB eFTB eTBF meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.symm meet nest pullF (tie_BT
    carry pullF pullB eBTF meet nest ht)) (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxx) ~ s5(xxy)` gives `xxz ~ yxx`, which ties the letters -/
theorem mirror_BTT_TTF (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri B T T) (tri T T F) :=
  have hb : K (tri T T B) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTB_FTT carry pullF pullB eFTB eBFT meet nest hb)
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.refl meet nest pullF T) ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxx) ~ s5(xxz)` gives `xxz ~ zxx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_BTT_TTB (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri B T T) (tri T T B) :=
  have hb : K (tri T T B) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.BTT_TTB_of_squares carry pullF pullB eTBF meet nest (ClosingPairs.squares_of_BTT_TTB carry pullF pullB
    eBTF eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(zxx) ~ s5(xxx)` gives `xxz ~ xxx`, which ties the letters -/
theorem mirror_BTT_TTT (h : K (tri (tri B (tri B B B) B) (tri T (tri T T T) T) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri B T T) (tri T T T) :=
  have hb : K (tri T T B) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_z carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTT_TTB carry pullF pullB eFTB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (tie_BT carry pullF pullB eBTF meet nest ht) (Base6.refl meet nest pullF T)
    (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyy) ~ s5(xyz)` gives `yyx ~ zyx`, which ties the letters -/
theorem mirror_TFF_TFB (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B))) :
    K (tri T F F) (tri T F B) :=
  have hb : K (tri F F T) (tri B F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFT_BFT carry pullF pullB eTFB meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.refl meet nest pullF F) (Base6.symm meet
    nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyy) ~ s5(xyx)` gives `yyx ~ xyx`, which ties the letters -/
theorem mirror_TFF_TFT (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri T F F) (tri T F T) :=
  have hb : K (tri F F T) (tri T F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFT_FFT carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.refl meet nest pullF F) (Base6.symm meet
    nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyy) ~ s5(xzy)` gives `yyx ~ yzx`, which ties the letters -/
theorem mirror_TFF_TBF (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri T F F) (tri T B F) :=
  have hb : K (tri F F T) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFT_FBT carry pullF pullB eTFB meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyy) ~ s5(xzz)` gives `yyx ~ zzx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_TFF_TBB (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri T F F) (tri T B B) :=
  have hb : K (tri F F T) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.TFF_TBB_of_squares carry pullF pullB eTFB eBFT meet nest (ClosingPairs.squares_of_FFT_BBT carry pullF
    pullB eTFB eBFT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyy) ~ s5(xzx)` gives `yyx ~ xzx`, which ties the letters -/
theorem mirror_TFF_TBT (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri T F F) (tri T B T) :=
  have hb : K (tri F F T) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBT_FFT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm
    meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyy) ~ s5(xxy)` gives `yyx ~ yxx`, which ties the letters -/
theorem mirror_TFF_TTF (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri T F F) (tri T T F) :=
  have hb : K (tri F F T) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTT_FFT carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.symm meet nest pullF ht) (Base6.refl meet
    nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyy) ~ s5(xxz)` gives `yyx ~ zxx`, which ties the letters -/
theorem mirror_TFF_TTB (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri T F F) (tri T T B) :=
  have hb : K (tri F F T) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FFT_BTT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.symm meet nest pullF ht) (Base6.symm meet
    nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyy) ~ s5(xxx)` gives `yyx ~ xxx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_TFF_TTT (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri T F F) (tri T T T) :=
  have hb : K (tri F F T) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.TFF_TTT_of_squares carry pullF pullB eTFB meet nest (ClosingPairs.squares_of_FFT_TTT carry pullF pullB
    eBFT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyz) ~ s5(xyx)` gives `zyx ~ xyx`, which ties the letters -/
theorem mirror_TFB_TFT (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T))) :
    K (tri T F B) (tri T F T) :=
  have hb : K (tri B F T) (tri T F T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFT_BFT carry pullF pullB eFTB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.refl meet nest pullF F) (tie_BT carry pullF
    pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyz) ~ s5(xzy)` gives `zyx ~ yzx`, which ties the letters -/
theorem mirror_TFB_TBF (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri T F B) (tri T B F) :=
  have hb : K (tri B F T) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBT_BFT carry pullF pullB eBTF eTFB eTBF eFBT meet nest (Base6.symm meet nest
    pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.trans meet nest pullF (tie_BT carry pullF pullB
    eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyz) ~ s5(xzz)` gives `zyx ~ zzx`, which ties the letters -/
theorem mirror_TFB_TBB (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri T F B) (tri T B B) :=
  have hb : K (tri B F T) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BFT_BBT carry pullF pullB eTBF meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyz) ~ s5(xzx)` gives `zyx ~ xzx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_TFB_TBT (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri T F B) (tri T B T) :=
  have hb : K (tri B F T) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.TFB_TBT_of_squares carry pullF pullB eFTB eTBF eFBT meet nest (ClosingPairs.squares_of_BFT_TBT carry
    pullF pullB eBTF eFTB eBFT eFBT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyz) ~ s5(xxy)` gives `zyx ~ yxx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_TFB_TTF (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri T F B) (tri T T F) :=
  have hb : K (tri B F T) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.TFB_TTF_of_squares carry pullF pullB eTFB meet nest (ClosingPairs.squares_of_FTT_BFT carry pullF pullB
    eFTB eBFT eTBF meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyz) ~ s5(xxz)` gives `zyx ~ zxx`, which ties the letters -/
theorem mirror_TFB_TTB (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri T F B) (tri T T B) :=
  have hb : K (tri B F T) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BTT_BFT carry pullF pullB eTBF eFBT meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.symm meet nest pullF ht) (Base6.refl meet
    nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyz) ~ s5(xxx)` gives `zyx ~ xxx`, which ties the letters -/
theorem mirror_TFB_TTT (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri T F B) (tri T T T) :=
  have hb : K (tri B F T) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTT_BFT carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.symm meet nest pullF ht) (tie_BT carry
    pullF pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyx) ~ s5(xzy)` gives `xyx ~ yzx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_TFT_TBF (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F))) :
    K (tri T F T) (tri T B F) :=
  have hb : K (tri T F T) (tri F B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.TFT_TBF_of_squares carry pullF pullB eBTF eTFB eBFT meet nest (ClosingPairs.squares_of_FBT_TFT carry
    pullF pullB eBTF eFTB eBFT eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyx) ~ s5(xzz)` gives `xyx ~ zzx`, which ties the letters -/
theorem mirror_TFT_TBB (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri T F T) (tri T B B) :=
  have hb : K (tri T F T) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFT_BBT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF
    meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyx) ~ s5(xzx)` gives `xyx ~ xzx`, which ties the letters -/
theorem mirror_TFT_TBT (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri T F T) (tri T B T) :=
  have hb : K (tri T F T) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFT_TBT carry pullF pullB eTFB meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)) (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyx) ~ s5(xxy)` gives `xyx ~ yxx`, which ties the letters -/
theorem mirror_TFT_TTF (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri T F T) (tri T T F) :=
  have hb : K (tri T F T) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TFT_FTT carry pullF pullB eFTB eBFT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.symm meet nest pullF ht) ht)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyx) ~ s5(xxz)` gives `xyx ~ zxx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_TFT_TTB (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri T F T) (tri T T B) :=
  have hb : K (tri T F T) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.TFT_TTB_of_squares carry pullF pullB eFTB eTBF meet nest (ClosingPairs.squares_of_BTT_TFT carry pullF
    pullB eTFB eBFT eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xyx) ~ s5(xxx)` gives `xyx ~ xxx`, which ties the letters -/
theorem mirror_TFT_TTT (h : K (tri (tri T (tri T T T) T) (tri F (tri F F F) F) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri T F T) (tri T T T) :=
  have hb : K (tri T F T) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_y carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTT_TFT carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.symm meet nest pullF ht) (Base6.refl meet
    nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzy) ~ s5(xzz)` gives `yzx ~ zzx`, which ties the letters -/
theorem mirror_TBF_TBB (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B))) :
    K (tri T B F) (tri T B B) :=
  have hb : K (tri F B T) (tri B B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FBT_BBT carry pullF pullB eTFB meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.refl meet nest pullF B) (Base6.symm meet
    nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzy) ~ s5(xzx)` gives `yzx ~ xzx`, which ties the letters -/
theorem mirror_TBF_TBT (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri T B F) (tri T B T) :=
  have hb : K (tri F B T) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBT_FBT carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.refl meet nest pullF B) (Base6.symm meet
    nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzy) ~ s5(xxy)` gives `yzx ~ yxx`, which ties the letters -/
theorem mirror_TBF_TTF (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri T B F) (tri T T F) :=
  have hb : K (tri F B T) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTT_FBT carry pullF pullB eBTF meet nest (Base6.symm meet nest pullF
    hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.refl meet nest pullF F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzy) ~ s5(xxz)` gives `yzx ~ zxx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_TBF_TTB (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri T B F) (tri T T B) :=
  have hb : K (tri F B T) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.TBF_TTB_of_squares carry pullF pullB eTBF meet nest (ClosingPairs.squares_of_FBT_BTT carry pullF pullB
    eBTF eTFB eFBT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzy) ~ s5(xxx)` gives `yzx ~ xxx`, which ties the letters -/
theorem mirror_TBF_TTT (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri T B F) (tri T T T) :=
  have hb : K (tri F B T) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTT_FBT carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest (Base6.symm meet
    nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.symm meet nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzz) ~ s5(xzx)` gives `zzx ~ xzx`, which ties the letters -/
theorem mirror_TBB_TBT (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T))) :
    K (tri T B B) (tri T B T) :=
  have hb : K (tri B B T) (tri T B T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBT_BBT carry pullF pullB eBTF meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.refl meet nest pullF B) (tie_BT carry pullF
    pullB eBTF meet nest ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzz) ~ s5(xxy)` gives `zzx ~ yxx`, which ties the letters -/
theorem mirror_TBB_TTF (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri T B B) (tri T T F) :=
  have hb : K (tri B B T) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTT_BBT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.symm
    meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzz) ~ s5(xxz)` gives `zzx ~ zxx`, which ties the letters -/
theorem mirror_TBB_TTB (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri T B B) (tri T T B) :=
  have hb : K (tri B B T) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_BTT_BBT carry pullF pullB eFBT meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.refl meet nest pullF B))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzz) ~ s5(xxx)` gives `zzx ~ xxx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_TBB_TTT (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri T B B) (tri T T T) :=
  have hb : K (tri B B T) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.TBB_TTT_of_squares carry pullF pullB eTBF meet nest (ClosingPairs.squares_of_BBT_TTT carry pullF pullB
    eFBT meet nest hb F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzx) ~ s5(xxy)` gives `xzx ~ yxx`, hence `yy.w ~ zz.w`, which gives the pair -/
theorem mirror_TBT_TTF (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F))) :
    K (tri T B T) (tri T T F) :=
  have hb : K (tri T B T) (tri F T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  (ClosingPairs.TBT_TTF_of_squares carry pullF pullB eBTF eTFB meet nest (ClosingPairs.squares_of_FTT_TBT carry pullF
    pullB eBFT eTBF eFBT meet nest (Base6.symm meet nest pullF hb) F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzx) ~ s5(xxz)` gives `xzx ~ zxx`, which ties the letters -/
theorem mirror_TBT_TTB (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri T B T) (tri T T B) :=
  have hb : K (tri T B T) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TBT_BTT carry pullF pullB eFBT meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.symm meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xzx) ~ s5(xxx)` gives `xzx ~ xxx`, which ties the letters -/
theorem mirror_TBT_TTT (h : K (tri (tri T (tri T T T) T) (tri B (tri B B B) B) (tri T (tri T T T) T)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri T B T) (tri T T T) :=
  have hb : K (tri T B T) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_z carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTT_TBT carry pullF pullB eFTB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (tie_BT carry pullF pullB eBTF meet nest ht)
    (Base6.refl meet nest pullF T))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxy) ~ s5(xxz)` gives `yxx ~ zxx`, which ties the letters -/
theorem mirror_TTF_TTB (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B))) :
    K (tri T T F) (tri T T B) :=
  have hb : K (tri F T T) (tri B T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_FTT_BTT carry pullF pullB eTFB meet nest hb)
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.refl meet nest pullF T) (Base6.symm meet
    nest pullF (Base6.trans meet nest pullF (tie_BT carry pullF pullB eBTF meet nest ht) ht)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxy) ~ s5(xxx)` gives `yxx ~ xxx`, which ties the letters -/
theorem mirror_TTF_TTT (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri F (tri F F F) F)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri T T F) (tri T T T) :=
  have hb : K (tri F T T) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_y carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTT_FTT carry pullF pullB meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.refl meet nest pullF T) (Base6.symm meet
    nest pullF ht))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `s5(xxz) ~ s5(xxx)` gives `zxx ~ xxx`, which ties the letters -/
theorem mirror_TTB_TTT (h : K (tri (tri T (tri T T T) T) (tri T (tri T T T) T) (tri B (tri B B B) B)) (tri (tri T (tri
  T T T) T) (tri T (tri T T T) T) (tri T (tri T T T) T))) :
    K (tri T T B) (tri T T T) :=
  have hb : K (tri B T T) (tri T T T) := (words_turned carry pullF pullB meet nest (MetaInst.lam_x carry pullF pullB
    eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_z carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest F) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (MetaInst.pass_x carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF
    eFBT meet nest F) (MetaInst.pass_x carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (MetaInst.lam_x
    carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) h)
  have ht : K T F := (Collapse.Six.col3_TTT_BTT carry pullF pullB eBTF meet nest (Base6.symm meet nest pullF hb))
  (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF T) (Base6.refl meet nest pullF T) (tie_BT carry pullF
    pullB eBTF meet nest ht))

end Lines
end MirrorThree
end Tristar3
