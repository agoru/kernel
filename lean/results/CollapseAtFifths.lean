module

prelude
public import Base6
public import SpineSix
public import MetaClose
public import CollapseForms
public import ClosingSteps
public import SixSpine
public import FrameFifths
public import CollapseAtCubes

/-! The collapse forms at length three, with the premise at the fifth powers of the letters. Each of the 240 pairs of
`CollapseForms` is read at the words `xxxxx`, `yyyyy`, `zzzzz` in place of `x`, `y`, `z`. Where the two words so read are
tied, the fifth powers of `x` and `y` are tied (`fifths_tied_u_v`), and so are `x` and `y` (`letters_tied_u_v`), since the
sixth powers of the letters are tied (`fifth_powers_TF`). The six exchanges hold at the fifth powers
(`Spine.FrameFifths`), so the collapse form of the pair applies there as it stands. Where the two words differ in one
place, the cancellations take off the other two, and one cube carries the tie left to the third letter (`third_fifth`). -/

@[expose] public section

namespace Tristar3
namespace CollapseAtFifths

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
/-- the cube of `q` carries `r` to `p` by the exchange `pqqq ~ qqqr`, so where the fifth powers of `r` and `q` are
tied, those of `p` and `q` are -/
theorem third_fifth {p q r : Word} (e : K (tri p q (tri q q q)) (tri q q (tri q r q)))
    (h : K (tri r r (tri r r r)) (tri q q (tri q q q))) : K (tri p p (tri p p p)) (tri q q (tri q q q)) :=
  (ClosingSteps.cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF e) (Base6.symm meet nest pullF e)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF e) (Base6.symm meet nest pullF e)
    (Base6.symm meet nest pullF e) q) (Base6.refl meet nest pullF (tri q q (tri q q q))) (Base6.refl meet nest pullF
    (tri q q (tri q q q))) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri q q (tri q
    q q))) (Base6.refl meet nest pullF (tri q q (tri q q q))) (Base6.refl meet nest pullF (tri q q (tri q q q))) q) h)

include carry pullF pullB meet nest in
/-- the same read back: where the fifth powers of `p` and `q` are tied, those of `r` and `q` are -/
theorem third_fifth_back {p q r : Word} (e : K (tri p q (tri q q q)) (tri q q (tri q r q)))
    (h : K (tri p p (tri p p p)) (tri q q (tri q q q))) : K (tri r r (tri r r r)) (tri q q (tri q q q)) :=
  (ClosingSteps.cube_carries_back carry pullF pullB meet nest (Base6.symm meet nest pullF e) (Base6.symm meet nest
    pullF e) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF e) (Base6.symm meet nest
    pullF e) (Base6.symm meet nest pullF e) q) (Base6.refl meet nest pullF (tri q q (tri q q q))) (Base6.refl meet
    nest pullF (tri q q (tri q q q))) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri
    q q (tri q q q))) (Base6.refl meet nest pullF (tri q q (tri q q q))) (Base6.refl meet nest pullF (tri q q (tri q q
    q))) q) h)

include carry pullF pullB meet nest in
/-- two words `a`, `b` whose sixth powers are tied in front of `b` are tied where their fifth powers are:
`a.aaaaa.b ~ b.bbbbb.b ~ b.aaaaa.b` -/
theorem fifths_tied_of_sixths {a b : Word} (l : K (tri a a (tri a a (tri a a b))) (tri b b (tri b b (tri b b b))))
    (h : K (tri a a (tri a a a)) (tri b b (tri b b b))) : K a b :=
  (pullB (tri a a (tri a a a)) b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
    pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a a) b) (MetaClose.k3 carry pullF pullB meet nest a a
    (Base6.n23 carry pullF pullB meet nest a a a a b))) (Base6.trans meet nest pullF l (Base6.symm meet nest pullF
    (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri b b b) b) (MetaClose.k3 carry pullF
    pullB meet nest b b (Base6.n23 carry pullF pullB meet nest b b b b b)))))) (carry _ _ b b (Base6.symm meet nest
    pullF h))))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- the fifth powers of `x` and `y` tied tie the two letters -/
theorem fifth_powers_TF (h : K (tri T T (tri T T T)) (tri F F (tri F F F))) : K T F :=
  (fifths_tied_of_sixths carry pullF pullB meet nest (Spine.Centre.lapF carry pullF pullB meet nest eBFT eBTF eTBF F)
    h)

include carry pullF pullB eFTB eTFB eFBT meet nest in
/-- the fifth powers of `x` and `z` tied tie the two letters -/
theorem fifth_powers_TB (h : K (tri T T (tri T T T)) (tri B B (tri B B B))) : K T B :=
  (fifths_tied_of_sixths carry pullF pullB meet nest (Spine.Centre.lapF carry pullF pullB meet nest eFBT eFTB eTFB B)
    h)

include carry pullF pullB eBTF eTFB eTBF meet nest in
/-- the fifth powers of `y` and `z` tied tie the two letters -/
theorem fifth_powers_FB (h : K (tri F F (tri F F F)) (tri B B (tri B B B))) : K F B :=
  (fifths_tied_of_sixths carry pullF pullB meet nest (Base6.symm meet nest pullF (Spine.Centre.lapF carry pullF pullB
    meet nest eTFB eTBF eBTF B)) h)

include pullF in
/-- `xxx ~ xxy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TTT_TTF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (pullF (tri T T (tri T T T)) (tri T T (tri T T T)) _ _ h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xxx ~ xxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTT_TTF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTT_TTF pullF h))

include carry pullF pullB eFTB meet nest in
/-- `xxx ~ xxz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TTT_TTB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF (pullF (tri T
    T (tri T T T)) (tri T T (tri T T T)) _ _ h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xxx ~ xxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTT_TTB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTT_TTB carry pullF pullB eFTB meet nest
    h))

include pullF in
/-- `yyx ~ yyy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FFT_FFF
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (pullF (tri F F (tri F F F)) (tri F F (tri F F F)) _ _ h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yyx ~ yyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFT_FFF
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFT_FFF pullF h))

include carry pullF pullB eTBF meet nest in
/-- `yyy ~ yyz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FFF_FFB
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (pullF (tri F F (tri F F F)) (tri F F
    (tri F F F)) _ _ h)) (Base6.symm meet nest pullF (pullF (tri F F (tri F F F)) (tri F F (tri F F F)) _ _ h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yyy ~ yyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFF_FFB
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFF_FFB carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eFTB meet nest in
/-- `zzx ~ zzz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_BBT_BBB
    (h : K (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF (pullF (tri B
    B (tri B B B)) (tri B B (tri B B B)) _ _ h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `zzx ~ zzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BBT_BBB
    (h : K (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BBT_BBB carry pullF pullB eFTB meet nest
    h))

include carry pullF pullB eTBF meet nest in
/-- `zzy ~ zzz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_BBF_BBB
    (h : K (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (pullF (tri B B (tri B B B)) (tri B B
    (tri B B B)) _ _ h)) (Base6.symm meet nest pullF (pullF (tri B B (tri B B B)) (tri B B (tri B B B)) _ _ h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `zzy ~ zzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BBF_BBB
    (h : K (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BBF_BBB carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eFTB meet nest in
/-- `xxx ~ xzx` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TTT_TBT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF
    (Spine.Six.midpull carry pullF pullB meet nest h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xxx ~ xzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTT_TBT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTT_TBT carry pullF pullB eFTB meet nest
    h))

include carry pullF pullB meet nest in
/-- `xxx ~ xyx` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TTT_TFT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Spine.Six.midpull carry pullF pullB meet nest h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xxx ~ xyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTT_TFT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTT_TFT carry pullF pullB meet nest h))

include carry pullF pullB meet nest in
/-- `yxy ~ yyy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FTF_FFF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Spine.Six.midpull carry pullF pullB meet nest h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yxy ~ yyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTF_FFF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTF_FFF carry pullF pullB meet nest h))

include carry pullF pullB eTBF meet nest in
/-- `yyy ~ yzy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FFF_FBF
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (Spine.Six.midpull carry pullF pullB meet
    nest h)) (Base6.symm meet nest pullF (Spine.Six.midpull carry pullF pullB meet nest h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yyy ~ yzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFF_FBF
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFF_FBF carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eFTB meet nest in
/-- `zxz ~ zzz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_BTB_BBB
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF
    (Spine.Six.midpull carry pullF pullB meet nest h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `zxz ~ zzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BTB_BBB
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BTB_BBB carry pullF pullB eFTB meet nest
    h))

include carry pullF pullB eTBF meet nest in
/-- `zyz ~ zzz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_BFB_BBB
    (h : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (Spine.Six.midpull carry pullF pullB meet
    nest h)) (Base6.symm meet nest pullF (Spine.Six.midpull carry pullF pullB meet nest h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `zyz ~ zzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BFB_BBB
    (h : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BFB_BBB carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxx ~ xyz` at the fifth powers ties `x^5` and `y^5`: `col3_TTT_TFB` -/
theorem fifths_tied_TTT_TFB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTT_TFB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxx ~ xyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTT_TFB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTT_TFB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxx ~ xzy` at the fifth powers ties `x^5` and `y^5`: `col3_TTT_TBF` -/
theorem fifths_tied_TTT_TBF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTT_TBF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cBFT tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxx ~ xzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTT_TBF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTT_TBF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yxz ~ yyy` at the fifth powers ties `x^5` and `y^5`: `col3_FTB_FFF` -/
theorem fifths_tied_FTB_FFF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FTB_FFF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yxz ~ yyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTB_FFF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTB_FFF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yyy ~ yzx` at the fifth powers ties `x^5` and `y^5`: `col3_FFF_FBT` -/
theorem fifths_tied_FFF_FBT
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FFF_FBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yyy ~ yzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFF_FBT
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFF_FBT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `zxy ~ zzz` at the fifth powers ties `x^5` and `y^5`: `col3_BTF_BBB` -/
theorem fifths_tied_BTF_BBB
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_BTF_BBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `zxy ~ zzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BTF_BBB
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BTF_BBB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `zyx ~ zzz` at the fifth powers ties `x^5` and `y^5`: `col3_BFT_BBB` -/
theorem fifths_tied_BFT_BBB
    (h : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_BFT_BBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T
    K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `zyx ~ zzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BFT_BBB
    (h : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BFT_BBB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include pullB in
/-- `xyy ~ yyy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TFF_FFF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (pullB (tri F F (tri F F F)) (tri F F (tri F F F)) _ _ h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xyy ~ yyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFF_FFF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFF_FFF pullB h))

include pullB in
/-- `xxx ~ yxx` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TTT_FTT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (pullB (tri T T (tri T T T)) (tri T T (tri T T T)) _ _ h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xxx ~ yxx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTT_FTT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTT_FTT pullB h))

include carry pullF pullB eFTB meet nest in
/-- `xxx ~ zxx` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TTT_BTT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF (pullB (tri T
    T (tri T T T)) (tri T T (tri T T T)) _ _ h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xxx ~ zxx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTT_BTT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTT_BTT carry pullF pullB eFTB meet nest
    h))

include carry pullF pullB eFBT meet nest in
/-- `xzz ~ zzz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TBB_BBB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eFBT (pullB (tri B
    B (tri B B B)) (tri B B (tri B B B)) _ _ h)) (Base6.symm meet nest pullF (pullB (tri B B (tri B B B)) (tri B B
    (tri B B B)) _ _ h))))

include carry pullF pullB eBTF eBFT eTBF eFBT meet nest in
/-- `xzz ~ zzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBB_BBB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBB_BBB carry pullF pullB eFBT meet nest
    h))

include carry pullF pullB eTBF meet nest in
/-- `yyy ~ zyy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FFF_BFF
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (pullB (tri F F (tri F F F)) (tri F F
    (tri F F F)) _ _ h)) (Base6.symm meet nest pullF (pullB (tri F F (tri F F F)) (tri F F (tri F F F)) _ _ h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yyy ~ zyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFF_BFF
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFF_BFF carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eTBF meet nest in
/-- `yzz ~ zzz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FBB_BBB
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (pullB (tri B B (tri B B B)) (tri B B
    (tri B B B)) _ _ h)) (Base6.symm meet nest pullF (pullB (tri B B (tri B B B)) (tri B B (tri B B B)) _ _ h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yzz ~ zzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBB_BBB
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBB_BBB carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yyy ~ zyz` at the fifth powers ties `x^5` and `y^5`: `col3_FFF_BFB` -/
theorem fifths_tied_FFF_BFB
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FFF_BFB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest)
    (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T
    K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yyy ~ zyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFF_BFB
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFF_BFB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `xxx ~ yxy` at the fifth powers ties `x^5` and `y^5`: `col3_TTT_FTF` -/
theorem fifths_tied_TTT_FTF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTT_FTF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xxx ~ yxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTT_FTF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTT_FTF carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxx ~ zxz` at the fifth powers ties `x^5` and `y^5`: `col3_TTT_BTB` -/
theorem fifths_tied_TTT_BTB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTT_BTB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTBF tri F B T K
    carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest)
    meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxx ~ zxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTT_BTB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTT_BTB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `xyx ~ yyy` at the fifth powers ties `x^5` and `y^5`: `col3_TFT_FFF` -/
theorem fifths_tied_TFT_FFF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFT_FFF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xyx ~ yyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFT_FFF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFT_FFF carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzx ~ zzz` at the fifth powers ties `x^5` and `y^5`: `col3_TBT_BBB` -/
theorem fifths_tied_TBT_BBB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBT_BBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzx ~ zzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBT_BBB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBT_BBB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yzy ~ zzz` at the fifth powers ties `x^5` and `y^5`: `col3_FBF_BBB` -/
theorem fifths_tied_FBF_BBB
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FBF_BBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yzy ~ zzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBF_BBB
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBF_BBB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yyy ~ zzz` at the fifth powers ties `x^5` and `y^5`: `col3_FFF_BBB` -/
theorem fifths_tied_FFF_BBB
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FFF_BBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest)
    (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K
    carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yyy ~ zzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFF_BBB
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFF_BBB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `xxx ~ yyy` at the fifth powers ties `x^5` and `y^5`: `col3_TTT_FFF` -/
theorem fifths_tied_TTT_FFF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTT_FFF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xxx ~ yyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTT_FFF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTT_FFF carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eTBF eFBT meet nest in
/-- `xxx ~ zzz` at the fifth powers ties `x^5` and `y^5`: `col3_TTT_BBB` -/
theorem fifths_tied_TTT_BBB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTT_BBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eBFT eTBF eFBT meet nest in
/-- `xxx ~ zzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTT_BBB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTT_BBB carry pullF pullB eTBF eFBT meet
    nest h))

include carry pullF pullB eTBF eFBT meet nest in
/-- `yyx ~ zzz` at the fifth powers ties `x^5` and `y^5`: `col3_FFT_BBB` -/
theorem fifths_tied_FFT_BBB
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FFT_BBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eBFT eTBF eFBT meet nest in
/-- `yyx ~ zzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFT_BBB
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFT_BBB carry pullF pullB eTBF eFBT meet
    nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `xxx ~ yyz` at the fifth powers ties `x^5` and `y^5`: `col3_TTT_FFB` -/
theorem fifths_tied_TTT_FFB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTT_FFB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xxx ~ yyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTT_FFB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTT_FFB carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `xxx ~ zzy` at the fifth powers ties `x^5` and `y^5`: `col3_FFT_BBB` at the letters renamed -/
theorem fifths_tied_TTT_BBF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (Collapse.Six.col3_FFT_BBB (F := (tri B B
    (tri B B B))) (B := (tri T T (tri T T T))) (T := (tri F F (tri F F F))) carry pullF pullB (Spine.FrameFifths.cBTF
    tri F B T K carry pullF pullB eBTF eFTB meet nest) meet nest (Base6.symm meet nest pullF h))) (Base6.symm meet
    nest pullF (Collapse.Six.col3_FFT_BBB (F := (tri B B (tri B B B))) (B := (tri T T (tri T T T))) (T := (tri F F
    (tri F F F))) carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest) meet
    nest (Base6.symm meet nest pullF h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xxx ~ zzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTT_BBF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTT_BBF carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eTBF eFBT meet nest in
/-- `xxy ~ zzz` at the fifth powers ties `x^5` and `y^5`: `col3_TTF_BBB` -/
theorem fifths_tied_TTF_BBB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTF_BBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eBFT eTBF eFBT meet nest in
/-- `xxy ~ zzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTF_BBB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTF_BBB carry pullF pullB eTBF eFBT meet
    nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `xxz ~ yyy` at the fifth powers ties `x^5` and `y^5`: `col3_TTB_FFF` -/
theorem fifths_tied_TTB_FFF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTB_FFF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xxz ~ yyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTB_FFF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTB_FFF carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yyy ~ zzx` at the fifth powers ties `x^5` and `y^5`: `col3_FFF_BBT` -/
theorem fifths_tied_FFF_BBT
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FFF_BBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest)
    (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yyy ~ zzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFF_BBT
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFF_BBT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyz ~ zzz` at the fifth powers ties `x^5` and `y^5`: `col3_TFB_BBB` -/
theorem fifths_tied_TFB_BBB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFB_BBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyz ~ zzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFB_BBB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFB_BBB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxx ~ yzx` at the fifth powers ties `x^5` and `y^5`: `col3_TTT_FBT` -/
theorem fifths_tied_TTT_FBT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTT_FBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxx ~ yzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTT_FBT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTT_FBT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxx ~ zyx` at the fifth powers ties `x^5` and `y^5`: `col3_TTT_BFT` -/
theorem fifths_tied_TTT_BFT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTT_BFT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxx ~ zyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTT_BFT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTT_BFT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzy ~ yyy` at the fifth powers ties `x^5` and `y^5`: `col3_TBF_FFF` -/
theorem fifths_tied_TBF_FFF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBF_FFF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzy ~ yyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBF_FFF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBF_FFF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yxz ~ zzz` at the fifth powers ties `x^5` and `y^5`: `col3_FTB_BBB` -/
theorem fifths_tied_FTB_BBB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FTB_BBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cBFT tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yxz ~ zzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTB_BBB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTB_BBB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yyy ~ zxy` at the fifth powers ties `x^5` and `y^5`: `col3_FFF_BTF` -/
theorem fifths_tied_FFF_BTF
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FFF_BTF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yyy ~ zxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFF_BTF
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFF_BTF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eTBF eFBT meet nest in
/-- `yxx ~ zzz` at the fifth powers ties `x^5` and `y^5`: `col3_FTT_BBB` -/
theorem fifths_tied_FTT_BBB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FTT_BBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eBFT eTBF eFBT meet nest in
/-- `yxx ~ zzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTT_BBB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTT_BBB carry pullF pullB eTBF eFBT meet
    nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxx ~ yzz` at the fifth powers ties `x^5` and `y^5`: `col3_TTT_FBB` -/
theorem fifths_tied_TTT_FBB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTT_FBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxx ~ yzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTT_FBB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTT_FBB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `xxx ~ zyy` at the fifth powers ties `x^5` and `y^5`: `col3_TTT_BFF` -/
theorem fifths_tied_TTT_BFF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTT_BFF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xxx ~ zyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTT_BFF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTT_BFF carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eTBF eFBT meet nest in
/-- `xyy ~ zzz` at the fifth powers ties `x^5` and `y^5`: `col3_TFF_BBB` -/
theorem fifths_tied_TFF_BBB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFF_BBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eBFT eTBF eFBT meet nest in
/-- `xyy ~ zzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFF_BBB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFF_BBB carry pullF pullB eTBF eFBT meet
    nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzz ~ yyy` at the fifth powers ties `x^5` and `y^5`: `col3_TBB_FFF` -/
theorem fifths_tied_TBB_FFF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBB_FFF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest)
    (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzz ~ yyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBB_FFF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBB_FFF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yyy ~ zxx` at the fifth powers ties `x^5` and `y^5`: `col3_FFF_BTT` -/
theorem fifths_tied_FFF_BTT
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FFF_BTT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest)
    (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yyy ~ zxx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFF_BTT
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFF_BTT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include pullF in
/-- `zzx ~ zzy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_BBT_BBF
    (h : K (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (pullF (tri B B (tri B B B)) (tri B B (tri B B B)) _ _ h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `zzx ~ zzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BBT_BBF
    (h : K (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BBT_BBF pullF h))

include carry pullF pullB eTBF meet nest in
/-- `xxy ~ xxz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TTF_TTB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (pullF (tri T T (tri T T T)) (tri T T
    (tri T T T)) _ _ h)) (Base6.symm meet nest pullF (pullF (tri T T (tri T T T)) (tri T T (tri T T T)) _ _ h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xxy ~ xxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTF_TTB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTF_TTB carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eFTB meet nest in
/-- `yyx ~ yyz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FFT_FFB
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF (pullF (tri F
    F (tri F F F)) (tri F F (tri F F F)) _ _ h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `yyx ~ yyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFT_FFB
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFT_FFB carry pullF pullB eFTB meet nest
    h))

include carry pullF pullB eTBF eFBT meet nest in
/-- `zyz ~ zzy` at the fifth powers ties `x^5` and `y^5`: `col3_BFB_BBF` -/
theorem fifths_tied_BFB_BBF
    (h : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_BFB_BBF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eBFT eTBF eFBT meet nest in
/-- `zyz ~ zzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BFB_BBF
    (h : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BFB_BBF carry pullF pullB eTBF eFBT meet
    nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `xxy ~ xyx` at the fifth powers ties `x^5` and `y^5`: `col3_TTF_TFT` -/
theorem fifths_tied_TTF_TFT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTF_TFT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xxy ~ xyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTF_TFT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTF_TFT carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxz ~ xzx` at the fifth powers ties `x^5` and `y^5`: `col3_TTB_TBT` -/
theorem fifths_tied_TTB_TBT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTB_TBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxz ~ xzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTB_TBT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTB_TBT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `yxy ~ yyx` at the fifth powers ties `x^5` and `y^5`: `col3_FTF_FFT` -/
theorem fifths_tied_FTF_FFT
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FTF_FFT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `yxy ~ yyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTF_FFT
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTF_FFT carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yyz ~ yzy` at the fifth powers ties `x^5` and `y^5`: `col3_FFB_FBF` -/
theorem fifths_tied_FFB_FBF
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FFB_FBF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest)
    (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yyz ~ yzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFB_FBF
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFB_FBF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eTBF eFBT meet nest in
/-- `zxz ~ zzx` at the fifth powers ties `x^5` and `y^5`: `col3_BTB_BBT` -/
theorem fifths_tied_BTB_BBT
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_BTB_BBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eBFT eTBF eFBT meet nest in
/-- `zxz ~ zzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BTB_BBT
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BTB_BBT carry pullF pullB eTBF eFBT meet
    nest h))

include carry pullF pullB meet nest in
/-- `xxy ~ xyy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TTF_TFF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Spine.Six.midpull carry pullF pullB meet nest h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xxy ~ xyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTF_TFF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTF_TFF carry pullF pullB meet nest h))

include carry pullF pullB eFTB meet nest in
/-- `xxz ~ xzz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TTB_TBB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF
    (Spine.Six.midpull carry pullF pullB meet nest h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xxz ~ xzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTB_TBB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTB_TBB carry pullF pullB eFTB meet nest
    h))

include carry pullF pullB meet nest in
/-- `yxx ~ yyx` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FTT_FFT
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Spine.Six.midpull carry pullF pullB meet nest h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yxx ~ yyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTT_FFT
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTT_FFT carry pullF pullB meet nest h))

include carry pullF pullB eTBF meet nest in
/-- `yyz ~ yzz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FFB_FBB
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (Spine.Six.midpull carry pullF pullB meet
    nest h)) (Base6.symm meet nest pullF (Spine.Six.midpull carry pullF pullB meet nest h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yyz ~ yzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFB_FBB
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFB_FBB carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eFTB meet nest in
/-- `zxx ~ zzx` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_BTT_BBT
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF
    (Spine.Six.midpull carry pullF pullB meet nest h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `zxx ~ zzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BTT_BBT
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BTT_BBT carry pullF pullB eFTB meet nest
    h))

include carry pullF pullB eTBF meet nest in
/-- `zyy ~ zzy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_BFF_BBF
    (h : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (Spine.Six.midpull carry pullF pullB meet
    nest h)) (Base6.symm meet nest pullF (Spine.Six.midpull carry pullF pullB meet nest h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `zyy ~ zzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BFF_BBF
    (h : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BFF_BBF carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB meet nest in
/-- `xxz ~ xyz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TTB_TFB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Spine.Six.midpull carry pullF pullB meet nest h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xxz ~ xyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTB_TFB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTB_TFB carry pullF pullB meet nest h))

include carry pullF pullB eFTB meet nest in
/-- `xxy ~ xzy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TTF_TBF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF
    (Spine.Six.midpull carry pullF pullB meet nest h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xxy ~ xzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTF_TBF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTF_TBF carry pullF pullB eFTB meet nest
    h))

include carry pullF pullB meet nest in
/-- `yxz ~ yyz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FTB_FFB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Spine.Six.midpull carry pullF pullB meet nest h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yxz ~ yyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTB_FFB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTB_FFB carry pullF pullB meet nest h))

include carry pullF pullB eTBF meet nest in
/-- `yyx ~ yzx` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FFT_FBT
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (Spine.Six.midpull carry pullF pullB meet
    nest h)) (Base6.symm meet nest pullF (Spine.Six.midpull carry pullF pullB meet nest h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yyx ~ yzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFT_FBT
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFT_FBT carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eFTB meet nest in
/-- `zxy ~ zzy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_BTF_BBF
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF
    (Spine.Six.midpull carry pullF pullB meet nest h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `zxy ~ zzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BTF_BBF
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BTF_BBF carry pullF pullB eFTB meet nest
    h))

include carry pullF pullB eTBF meet nest in
/-- `zyx ~ zzx` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_BFT_BBT
    (h : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (Spine.Six.midpull carry pullF pullB meet
    nest h)) (Base6.symm meet nest pullF (Spine.Six.midpull carry pullF pullB meet nest h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `zyx ~ zzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BFT_BBT
    (h : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BFT_BBT carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `zxx ~ zzy` at the fifth powers ties `x^5` and `y^5`: `col3_BTT_BBF` -/
theorem fifths_tied_BTT_BBF
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_BTT_BBF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `zxx ~ zzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BTT_BBF
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BTT_BBF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxy ~ xzz` at the fifth powers ties `x^5` and `y^5`: `col3_TTF_TBB` -/
theorem fifths_tied_TTF_TBB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTF_TBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cBFT tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxy ~ xzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTF_TBB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTF_TBB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxz ~ xyy` at the fifth powers ties `x^5` and `y^5`: `col3_TTB_TFF` -/
theorem fifths_tied_TTB_TFF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTB_TFF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxz ~ xyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTB_TFF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTB_TFF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yxx ~ yyz` at the fifth powers ties `x^5` and `y^5`: `col3_FTT_FFB` -/
theorem fifths_tied_FTT_FFB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FTT_FFB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yxx ~ yyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTT_FFB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTT_FFB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yyx ~ yzz` at the fifth powers ties `x^5` and `y^5`: `col3_FFT_FBB` -/
theorem fifths_tied_FFT_FBB
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FFT_FBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yyx ~ yzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFT_FBB
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFT_FBB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `zyy ~ zzx` at the fifth powers ties `x^5` and `y^5`: `col3_BFF_BBT` -/
theorem fifths_tied_BFF_BBT
    (h : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_BFF_BBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cBFT tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `zyy ~ zzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BFF_BBT
    (h : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BFF_BBT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include pullB in
/-- `xxy ~ yxy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TTF_FTF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (pullB (tri T T (tri T T T)) (tri F F (tri F F F)) _ _ h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xxy ~ yxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTF_FTF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTF_FTF pullB h))

include carry pullF pullB eFTB meet nest in
/-- `xxz ~ zxz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TTB_BTB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF (pullB (tri T
    T (tri T T T)) (tri B B (tri B B B)) _ _ h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xxz ~ zxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTB_BTB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTB_BTB carry pullF pullB eFTB meet nest
    h))

include pullB in
/-- `xyx ~ yyx` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TFT_FFT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (pullB (tri F F (tri F F F)) (tri T T (tri T T T)) _ _ h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xyx ~ yyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFT_FFT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFT_FFT pullB h))

include carry pullF pullB eFTB meet nest in
/-- `xzx ~ zzx` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TBT_BBT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF (pullB (tri B
    B (tri B B B)) (tri T T (tri T T T)) _ _ h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xzx ~ zzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBT_BBT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBT_BBT carry pullF pullB eFTB meet nest
    h))

include carry pullF pullB eTBF meet nest in
/-- `yyz ~ zyz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FFB_BFB
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (pullB (tri F F (tri F F F)) (tri B B
    (tri B B B)) _ _ h)) (Base6.symm meet nest pullF (pullB (tri F F (tri F F F)) (tri B B (tri B B B)) _ _ h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yyz ~ zyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFB_BFB
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFB_BFB carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eTBF meet nest in
/-- `yzy ~ zzy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FBF_BBF
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (pullB (tri B B (tri B B B)) (tri F F
    (tri F F F)) _ _ h)) (Base6.symm meet nest pullF (pullB (tri B B (tri B B B)) (tri F F (tri F F F)) _ _ h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yzy ~ zzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBF_BBF
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBF_BBF carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eTBF eFBT meet nest in
/-- `xzz ~ zzy` at the fifth powers ties `x^5` and `y^5`: `col3_TBB_BBF` -/
theorem fifths_tied_TBB_BBF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBB_BBF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eBFT eTBF eFBT meet nest in
/-- `xzz ~ zzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBB_BBF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBB_BBF carry pullF pullB eTBF eFBT meet
    nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxy ~ zxx` at the fifth powers ties `x^5` and `y^5`: `col3_TTF_BTT` -/
theorem fifths_tied_TTF_BTT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTF_BTT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxy ~ zxx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTF_BTT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTF_BTT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `xxz ~ yxx` at the fifth powers ties `x^5` and `y^5`: `col3_TTB_FTT` -/
theorem fifths_tied_TTB_FTT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTB_FTT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xxz ~ yxx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTB_FTT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTB_FTT carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `xyy ~ yyz` at the fifth powers ties `x^5` and `y^5`: `col3_TFF_FFB` -/
theorem fifths_tied_TFF_FFB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFF_FFB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xyy ~ yyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFF_FFB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFF_FFB carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yyx ~ zyy` at the fifth powers ties `x^5` and `y^5`: `col3_FFT_BFF` -/
theorem fifths_tied_FFT_BFF
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FFT_BFF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest)
    (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yyx ~ zyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFT_BFF
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFT_BFF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `yzz ~ zzx` at the fifth powers ties `x^5` and `y^5`: `col3_FBB_BBT` -/
theorem fifths_tied_FBB_BBT
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FBB_BBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `yzz ~ zzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBB_BBT
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBB_BBT carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include pullB in
/-- `xyz ~ yyz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TFB_FFB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (pullB (tri F F (tri F F F)) (tri B B (tri B B B)) _ _ h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xyz ~ yyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFB_FFB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFB_FFB pullB h))

include carry pullF pullB eFTB meet nest in
/-- `xxy ~ zxy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TTF_BTF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF (pullB (tri T
    T (tri T T T)) (tri F F (tri F F F)) _ _ h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xxy ~ zxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTF_BTF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTF_BTF carry pullF pullB eFTB meet nest
    h))

include pullB in
/-- `xxz ~ yxz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TTB_FTB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (pullB (tri T T (tri T T T)) (tri B B (tri B B B)) _ _ h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xxz ~ yxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTB_FTB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTB_FTB pullB h))

include carry pullF pullB eFTB meet nest in
/-- `xzy ~ zzy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TBF_BBF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF (pullB (tri B
    B (tri B B B)) (tri F F (tri F F F)) _ _ h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xzy ~ zzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBF_BBF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBF_BBF carry pullF pullB eFTB meet nest
    h))

include carry pullF pullB eTBF meet nest in
/-- `yyx ~ zyx` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FFT_BFT
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (pullB (tri F F (tri F F F)) (tri T T
    (tri T T T)) _ _ h)) (Base6.symm meet nest pullF (pullB (tri F F (tri F F F)) (tri T T (tri T T T)) _ _ h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yyx ~ zyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFT_BFT
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFT_BFT carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eTBF meet nest in
/-- `yzx ~ zzx` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FBT_BBT
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (pullB (tri B B (tri B B B)) (tri T T
    (tri T T T)) _ _ h)) (Base6.symm meet nest pullF (pullB (tri B B (tri B B B)) (tri T T (tri T T T)) _ _ h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yzx ~ zzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBT_BBT
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBT_BBT carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzz ~ yyz` at the fifth powers ties `x^5` and `y^5`: `col3_TBB_FFB` -/
theorem fifths_tied_TBB_FFB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBB_FFB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzz ~ yyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBB_FFB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBB_FFB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxy ~ zyy` at the fifth powers ties `x^5` and `y^5`: `col3_TTF_BFF` -/
theorem fifths_tied_TTF_BFF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTF_BFF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxy ~ zyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTF_BFF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTF_BFF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxz ~ yzz` at the fifth powers ties `x^5` and `y^5`: `col3_TTB_FBB` -/
theorem fifths_tied_TTB_FBB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTB_FBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxz ~ yzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTB_FBB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTB_FBB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyy ~ zzy` at the fifth powers ties `x^5` and `y^5`: `col3_TFF_BBF` -/
theorem fifths_tied_TFF_BBF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFF_BBF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyy ~ zzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFF_BBF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFF_BBF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yxx ~ zzx` at the fifth powers ties `x^5` and `y^5`: `col3_FTT_BBT` -/
theorem fifths_tied_FTT_BBT
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FTT_BBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yxx ~ zzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTT_BBT
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTT_BBT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yyx ~ zxx` at the fifth powers ties `x^5` and `y^5`: `col3_FFT_BTT` -/
theorem fifths_tied_FFT_BTT
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FFT_BTT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yyx ~ zxx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFT_BTT
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFT_BTT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include pullF in
/-- `xyx ~ xyy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TFT_TFF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (pullF (tri T T (tri T T T)) (tri F F (tri F F F)) _ _ h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xyx ~ xyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFT_TFF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFT_TFF pullF h))

include carry pullF pullB eFTB meet nest in
/-- `xzx ~ xzz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TBT_TBB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF (pullF (tri T
    T (tri T T T)) (tri B B (tri B B B)) _ _ h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xzx ~ xzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBT_TBB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBT_TBB carry pullF pullB eFTB meet nest
    h))

include pullF in
/-- `yxx ~ yxy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FTT_FTF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (pullF (tri F F (tri F F F)) (tri T T (tri T T T)) _ _ h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yxx ~ yxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTT_FTF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTT_FTF pullF h))

include carry pullF pullB eTBF meet nest in
/-- `yzy ~ yzz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FBF_FBB
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (pullF (tri F F (tri F F F)) (tri B B
    (tri B B B)) _ _ h)) (Base6.symm meet nest pullF (pullF (tri F F (tri F F F)) (tri B B (tri B B B)) _ _ h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yzy ~ yzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBF_FBB
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBF_FBB carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eFTB meet nest in
/-- `zxx ~ zxz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_BTT_BTB
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF (pullF (tri B
    B (tri B B B)) (tri T T (tri T T T)) _ _ h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `zxx ~ zxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BTT_BTB
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BTT_BTB carry pullF pullB eFTB meet nest
    h))

include carry pullF pullB eTBF meet nest in
/-- `zyy ~ zyz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_BFF_BFB
    (h : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (pullF (tri B B (tri B B B)) (tri F F
    (tri F F F)) _ _ h)) (Base6.symm meet nest pullF (pullF (tri B B (tri B B B)) (tri F F (tri F F F)) _ _ h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `zyy ~ zyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BFF_BFB
    (h : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BFF_BFB carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB meet nest in
/-- `zxz ~ zyz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_BTB_BFB
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Spine.Six.midpull carry pullF pullB meet nest h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `zxz ~ zyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BTB_BFB
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BTB_BFB carry pullF pullB meet nest h))

include carry pullF pullB eTBF meet nest in
/-- `xyx ~ xzx` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TFT_TBT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (Spine.Six.midpull carry pullF pullB meet
    nest h)) (Base6.symm meet nest pullF (Spine.Six.midpull carry pullF pullB meet nest h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xyx ~ xzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFT_TBT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFT_TBT carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eFTB meet nest in
/-- `yxy ~ yzy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FTF_FBF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF
    (Spine.Six.midpull carry pullF pullB meet nest h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `yxy ~ yzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTF_FBF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTF_FBF carry pullF pullB eFTB meet nest
    h))

include carry pullF pullB eTBF eFBT meet nest in
/-- `yzz ~ zyz` at the fifth powers ties `x^5` and `y^5`: `col3_FBB_BFB` -/
theorem fifths_tied_FBB_BFB
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FBB_BFB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eBFT eTBF eFBT meet nest in
/-- `yzz ~ zyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBB_BFB
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBB_BFB carry pullF pullB eTBF eFBT meet
    nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `xyx ~ yxx` at the fifth powers ties `x^5` and `y^5`: `col3_TFT_FTT` -/
theorem fifths_tied_TFT_FTT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFT_FTT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xyx ~ yxx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFT_FTT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFT_FTT carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `xyy ~ yxy` at the fifth powers ties `x^5` and `y^5`: `col3_TFF_FTF` -/
theorem fifths_tied_TFF_FTF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFF_FTF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xyy ~ yxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFF_FTF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFF_FTF carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eTBF eFBT meet nest in
/-- `xzx ~ zxx` at the fifth powers ties `x^5` and `y^5`: `col3_TBT_BTT` -/
theorem fifths_tied_TBT_BTT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBT_BTT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eBFT eTBF eFBT meet nest in
/-- `xzx ~ zxx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBT_BTT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBT_BTT carry pullF pullB eTBF eFBT meet
    nest h))

include carry pullF pullB eTBF eFBT meet nest in
/-- `xzz ~ zxz` at the fifth powers ties `x^5` and `y^5`: `col3_TBB_BTB` -/
theorem fifths_tied_TBB_BTB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBB_BTB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eBFT eTBF eFBT meet nest in
/-- `xzz ~ zxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBB_BTB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBB_BTB carry pullF pullB eTBF eFBT meet
    nest h))

include carry pullF pullB eTBF eFBT meet nest in
/-- `yzy ~ zyy` at the fifth powers ties `x^5` and `y^5`: `passing` -/
theorem fifths_tied_FBF_BFF
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (CollapseAtCubes.passing (x := (tri F F (tri F F F))) (y := (tri B B (tri B B B))) (z :=
    (tri T T (tri T T T))) (w := (tri F F (tri F F F))) carry pullF pullB meet nest (Spine.FrameFifths.cTBF tri F B T
    K carry pullF pullB eTBF eFBT meet nest) h))

include carry pullF pullB eBTF eBFT eTBF eFBT meet nest in
/-- `yzy ~ zyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBF_BFF
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBF_BFF carry pullF pullB eTBF eFBT meet
    nest h))

include pullB in
/-- `xzx ~ yzx` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TBT_FBT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (pullB (tri B B (tri B B B)) (tri T T (tri T T T)) _ _ h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xzx ~ yzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBT_FBT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBT_FBT pullB h))

include carry pullF pullB eFTB meet nest in
/-- `xyx ~ zyx` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TFT_BFT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF (pullB (tri F
    F (tri F F F)) (tri T T (tri T T T)) _ _ h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xyx ~ zyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFT_BFT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFT_BFT carry pullF pullB eFTB meet nest
    h))

include carry pullF pullB eFTB meet nest in
/-- `xyz ~ zyz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TFB_BFB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF (pullB (tri F
    F (tri F F F)) (tri B B (tri B B B)) _ _ h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xyz ~ zyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFB_BFB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFB_BFB carry pullF pullB eFTB meet nest
    h))

include pullB in
/-- `xzy ~ yzy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TBF_FBF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (pullB (tri B B (tri B B B)) (tri F F (tri F F F)) _ _ h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xzy ~ yzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBF_FBF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBF_FBF pullB h))

include carry pullF pullB eTBF meet nest in
/-- `yxy ~ zxy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FTF_BTF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (pullB (tri T T (tri T T T)) (tri F F
    (tri F F F)) _ _ h)) (Base6.symm meet nest pullF (pullB (tri T T (tri T T T)) (tri F F (tri F F F)) _ _ h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yxy ~ zxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTF_BTF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTF_BTF carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eTBF meet nest in
/-- `yxz ~ zxz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FTB_BTB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (pullB (tri T T (tri T T T)) (tri B B
    (tri B B B)) _ _ h)) (Base6.symm meet nest pullF (pullB (tri T T (tri T T T)) (tri B B (tri B B B)) _ _ h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yxz ~ zxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTB_BTB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTB_BTB carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB meet nest in
/-- `zxx ~ zyx` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_BTT_BFT
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Spine.Six.midpull carry pullF pullB meet nest h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `zxx ~ zyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BTT_BFT
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BTT_BFT carry pullF pullB meet nest h))

include carry pullF pullB eTBF meet nest in
/-- `xyy ~ xzy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TFF_TBF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (Spine.Six.midpull carry pullF pullB meet
    nest h)) (Base6.symm meet nest pullF (Spine.Six.midpull carry pullF pullB meet nest h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xyy ~ xzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFF_TBF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFF_TBF carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eTBF meet nest in
/-- `xyz ~ xzz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TFB_TBB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (Spine.Six.midpull carry pullF pullB meet
    nest h)) (Base6.symm meet nest pullF (Spine.Six.midpull carry pullF pullB meet nest h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xyz ~ xzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFB_TBB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFB_TBB carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eFTB meet nest in
/-- `yxx ~ yzx` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FTT_FBT
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF
    (Spine.Six.midpull carry pullF pullB meet nest h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `yxx ~ yzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTT_FBT
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTT_FBT carry pullF pullB eFTB meet nest
    h))

include carry pullF pullB eFTB meet nest in
/-- `yxz ~ yzz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FTB_FBB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF
    (Spine.Six.midpull carry pullF pullB meet nest h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `yxz ~ yzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTB_FBB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTB_FBB carry pullF pullB eFTB meet nest
    h))

include carry pullF pullB meet nest in
/-- `zxy ~ zyy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_BTF_BFF
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Spine.Six.midpull carry pullF pullB meet nest h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `zxy ~ zyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BTF_BFF
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BTF_BFF carry pullF pullB meet nest h))

include pullB in
/-- `xzz ~ yzz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TBB_FBB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (pullB (tri B B (tri B B B)) (tri B B (tri B B B)) _ _ h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xzz ~ yzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBB_FBB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBB_FBB pullB h))

include carry pullF pullB eFTB meet nest in
/-- `xyy ~ zyy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TFF_BFF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF (pullB (tri F
    F (tri F F F)) (tri F F (tri F F F)) _ _ h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xyy ~ zyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFF_BFF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFF_BFF carry pullF pullB eFTB meet nest
    h))

include carry pullF pullB eTBF meet nest in
/-- `yxx ~ zxx` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FTT_BTT
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (pullB (tri T T (tri T T T)) (tri T T
    (tri T T T)) _ _ h)) (Base6.symm meet nest pullF (pullB (tri T T (tri T T T)) (tri T T (tri T T T)) _ _ h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yxx ~ zxx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTT_BTT
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTT_BTT carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzy ~ zzx` at the fifth powers ties `x^5` and `y^5`: `col3_TBF_BBT` -/
theorem fifths_tied_TBF_BBT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBF_BBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzy ~ zzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBF_BBT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBF_BBT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxy ~ yxz` at the fifth powers ties `x^5` and `y^5`: `col3_TTF_FTB` -/
theorem fifths_tied_TTF_FTB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTF_FTB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxy ~ yxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTF_FTB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTF_FTB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxz ~ zxy` at the fifth powers ties `x^5` and `y^5`: `col3_TTB_BTF` -/
theorem fifths_tied_TTB_BTF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTB_BTF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxz ~ zxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTB_BTF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTB_BTF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyz ~ yyx` at the fifth powers ties `x^5` and `y^5`: `col3_TFB_FFT` -/
theorem fifths_tied_TFB_FFT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFB_FFT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyz ~ yyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFB_FFT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFB_FFT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yyz ~ zyx` at the fifth powers ties `x^5` and `y^5`: `col3_FFB_BFT` -/
theorem fifths_tied_FFB_BFT
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FFB_BFT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yyz ~ zyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFB_BFT
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFB_BFT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yzx ~ zzy` at the fifth powers ties `x^5` and `y^5`: `col3_FBT_BBF` -/
theorem fifths_tied_FBT_BBF
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FBT_BBF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yzx ~ zzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBT_BBF
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBT_BBF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxy ~ yyx` at the fifth powers ties `x^5` and `y^5`: `col3_TTF_FFT` -/
theorem fifths_tied_TTF_FFT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTF_FFT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxy ~ yyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTF_FFT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTF_FFT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxz ~ zzx` at the fifth powers ties `x^5` and `y^5`: `col3_TTB_BBT` -/
theorem fifths_tied_TTB_BBT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTB_BBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxz ~ zzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTB_BBT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTB_BBT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yyz ~ zzy` at the fifth powers ties `x^5` and `y^5`: `col3_FFB_BBF` -/
theorem fifths_tied_FFB_BBF
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FFB_BBF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yyz ~ zzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFB_BBF
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFB_BBF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yyx ~ zzy` at the fifth powers ties `x^5` and `y^5`: `col3_FFT_BBF` -/
theorem fifths_tied_FFT_BBF
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FFT_BBF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yyx ~ zzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFT_BBF
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFT_BBF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxy ~ yyz` at the fifth powers ties `x^5` and `y^5`: `col3_TTF_FFB` -/
theorem fifths_tied_TTF_FFB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTF_FFB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxy ~ yyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTF_FFB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTF_FFB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxy ~ zzx` at the fifth powers ties `x^5` and `y^5`: `col3_TTF_BBT` -/
theorem fifths_tied_TTF_BBT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTF_BBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxy ~ zzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTF_BBT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTF_BBT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxz ~ yyx` at the fifth powers ties `x^5` and `y^5`: `col3_TTB_FFT` -/
theorem fifths_tied_TTB_FFT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTB_FFT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cBFT tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxz ~ yyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTB_FFT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTB_FFT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxz ~ zzy` at the fifth powers ties `x^5` and `y^5`: `col3_TTB_BBF` -/
theorem fifths_tied_TTB_BBF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTB_BBF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxz ~ zzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTB_BBF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTB_BBF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yyz ~ zzx` at the fifth powers ties `x^5` and `y^5`: `col3_FFB_BBT` -/
theorem fifths_tied_FFB_BBT
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FFB_BBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yyz ~ zzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFB_BBT
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFB_BBT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxz ~ zyx` at the fifth powers ties `x^5` and `y^5`: `col3_TTB_BFT` -/
theorem fifths_tied_TTB_BFT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTB_BFT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxz ~ zyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTB_BFT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTB_BFT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxy ~ yzx` at the fifth powers ties `x^5` and `y^5`: `col3_TTF_FBT` -/
theorem fifths_tied_TTF_FBT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTF_FBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxy ~ yzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTF_FBT
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTF_FBT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyz ~ zzx` at the fifth powers ties `x^5` and `y^5`: `col3_TFB_BBT` -/
theorem fifths_tied_TFB_BBT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFB_BBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyz ~ zzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFB_BBT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFB_BBT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzy ~ yyx` at the fifth powers ties `x^5` and `y^5`: `col3_TBF_FFT` -/
theorem fifths_tied_TBF_FFT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBF_FFT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzy ~ yyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBF_FFT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBF_FFT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yxz ~ zzy` at the fifth powers ties `x^5` and `y^5`: `col3_FTB_BBF` -/
theorem fifths_tied_FTB_BBF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FTB_BBF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yxz ~ zzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTB_BBF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTB_BBF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yyz ~ zxy` at the fifth powers ties `x^5` and `y^5`: `col3_FFB_BTF` -/
theorem fifths_tied_FFB_BTF
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FFB_BTF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yyz ~ zxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFB_BTF
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFB_BTF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yyz ~ zxz` at the fifth powers ties `x^5` and `y^5`: `col3_FFB_BTB` -/
theorem fifths_tied_FFB_BTB
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FFB_BTB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yyz ~ zxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFB_BTB
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFB_BTB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxy ~ yzy` at the fifth powers ties `x^5` and `y^5`: `col3_TTF_FBF` -/
theorem fifths_tied_TTF_FBF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTF_FBF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxy ~ yzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTF_FBF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTF_FBF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxz ~ zyz` at the fifth powers ties `x^5` and `y^5`: `col3_TTB_BFB` -/
theorem fifths_tied_TTB_BFB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTB_BFB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxz ~ zyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTB_BFB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTB_BFB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyx ~ zzx` at the fifth powers ties `x^5` and `y^5`: `col3_TFT_BBT` -/
theorem fifths_tied_TFT_BBT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFT_BBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyx ~ zzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFT_BBT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFT_BBT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzx ~ yyx` at the fifth powers ties `x^5` and `y^5`: `col3_TBT_FFT` -/
theorem fifths_tied_TBT_FFT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBT_FFT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzx ~ yyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBT_FFT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBT_FFT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yxy ~ zzy` at the fifth powers ties `x^5` and `y^5`: `col3_FTF_BBF` -/
theorem fifths_tied_FTF_BBF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FTF_BBF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yxy ~ zzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTF_BBF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTF_BBF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xxz ~ yzy` at the fifth powers ties `x^5` and `y^5`: `col3_TTB_FBF` -/
theorem fifths_tied_TTB_FBF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTB_FBF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTBF tri F B T K
    carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xxz ~ yzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTB_FBF
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTB_FBF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `xxy ~ zyz` at the fifth powers ties `x^5` and `y^5`: `col3_TTF_BFB` -/
theorem fifths_tied_TTF_BFB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TTF_BFB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xxy ~ zyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TTF_BFB
    (h : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TTF_BFB carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyx ~ zzy` at the fifth powers ties `x^5` and `y^5`: `col3_TFT_BBF` -/
theorem fifths_tied_TFT_BBF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFT_BBF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T
    K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyx ~ zzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFT_BBF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFT_BBF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzx ~ yyz` at the fifth powers ties `x^5` and `y^5`: `col3_TBT_FFB` -/
theorem fifths_tied_TBT_FFB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBT_FFB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest)
    (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cFBT tri F B T
    K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzx ~ yyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBT_FFB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBT_FFB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yxy ~ zzx` at the fifth powers ties `x^5` and `y^5`: `col3_FTF_BBT` -/
theorem fifths_tied_FTF_BBT
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FTF_BBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T
    K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yxy ~ zzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTF_BBT
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTF_BBT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `yyx ~ zxz` at the fifth powers ties `x^5` and `y^5`: `col3_FFT_BTB` -/
theorem fifths_tied_FFT_BTB
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FFT_BTB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `yyx ~ zxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FFT_BTB
    (h : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FFT_BTB carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include pullF in
/-- `xzx ~ xzy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TBT_TBF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (pullF (tri T T (tri T T T)) (tri B B (tri B B B)) _ _ h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xzx ~ xzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBT_TBF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBT_TBF pullF h))

include carry pullF pullB eFTB meet nest in
/-- `xyx ~ xyz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TFT_TFB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF (pullF (tri T
    T (tri T T T)) (tri F F (tri F F F)) _ _ h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xyx ~ xyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFT_TFB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFT_TFB carry pullF pullB eFTB meet nest
    h))

include carry pullF pullB eTBF meet nest in
/-- `yxy ~ yxz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FTF_FTB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (pullF (tri F F (tri F F F)) (tri T T
    (tri T T T)) _ _ h)) (Base6.symm meet nest pullF (pullF (tri F F (tri F F F)) (tri T T (tri T T T)) _ _ h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yxy ~ yxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTF_FTB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTF_FTB carry pullF pullB eTBF meet nest
    h))

include pullF in
/-- `yzx ~ yzy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FBT_FBF
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (pullF (tri F F (tri F F F)) (tri B B (tri B B B)) _ _ h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `yzx ~ yzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBT_FBF
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBT_FBF pullF h))

include carry pullF pullB eTBF meet nest in
/-- `zxy ~ zxz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_BTF_BTB
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (pullF (tri B B (tri B B B)) (tri T T
    (tri T T T)) _ _ h)) (Base6.symm meet nest pullF (pullF (tri B B (tri B B B)) (tri T T (tri T T T)) _ _ h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `zxy ~ zxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BTF_BTB
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BTF_BTB carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eFTB meet nest in
/-- `zyx ~ zyz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_BFT_BFB
    (h : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF (pullF (tri B
    B (tri B B B)) (tri F F (tri F F F)) _ _ h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `zyx ~ zyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BFT_BFB
    (h : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BFT_BFB carry pullF pullB eFTB meet nest
    h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yxy ~ yzz` at the fifth powers ties `x^5` and `y^5`: `col3_FTF_FBB` -/
theorem fifths_tied_FTF_FBB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FTF_FBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yxy ~ yzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTF_FBB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTF_FBB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyx ~ xzz` at the fifth powers ties `x^5` and `y^5`: `col3_TFT_TBB` -/
theorem fifths_tied_TFT_TBB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFT_TBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cBFT tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyx ~ xzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFT_TBB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFT_TBB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyy ~ xzx` at the fifth powers ties `x^5` and `y^5`: `col3_TFF_TBT` -/
theorem fifths_tied_TFF_TBT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFF_TBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyy ~ xzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFF_TBT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFF_TBT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yxx ~ yzy` at the fifth powers ties `x^5` and `y^5`: `col3_FTT_FBF` -/
theorem fifths_tied_FTT_FBF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FTT_FBF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yxx ~ yzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTT_FBF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTT_FBF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `zxx ~ zyz` at the fifth powers ties `x^5` and `y^5`: `col3_BTT_BFB` -/
theorem fifths_tied_BTT_BFB
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_BTT_BFB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `zxx ~ zyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BTT_BFB
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BTT_BFB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `zxz ~ zyy` at the fifth powers ties `x^5` and `y^5`: `col3_BTB_BFF` -/
theorem fifths_tied_BTB_BFF
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_BTB_BFF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `zxz ~ zyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BTB_BFF
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BTB_BFF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyx ~ yxz` at the fifth powers ties `x^5` and `y^5`: `col3_TFT_FTB` -/
theorem fifths_tied_TFT_FTB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFT_FTB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTBF tri F B T K
    carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest)
    meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyx ~ yxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFT_FTB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFT_FTB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyz ~ yxy` at the fifth powers ties `x^5` and `y^5`: `col3_TFB_FTF` -/
theorem fifths_tied_TFB_FTF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFB_FTF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest)
    (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T
    K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyz ~ yxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFB_FTF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFB_FTF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `xzx ~ zxy` at the fifth powers ties `x^5` and `y^5`: `col3_TBT_BTF` -/
theorem fifths_tied_TBT_BTF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBT_BTF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xzx ~ zxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBT_BTF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBT_BTF carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzy ~ zxz` at the fifth powers ties `x^5` and `y^5`: `col3_TBF_BTB` -/
theorem fifths_tied_TBF_BTB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBF_BTB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzy ~ zxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBF_BTB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBF_BTB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yzx ~ zyz` at the fifth powers ties `x^5` and `y^5`: `col3_FBT_BFB` -/
theorem fifths_tied_FBT_BFB
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FBT_BFB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yzx ~ zyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBT_BFB
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBT_BFB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `yzy ~ zyx` at the fifth powers ties `x^5` and `y^5`: `col3_FBF_BFT` -/
theorem fifths_tied_FBF_BFT
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FBF_BFT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `yzy ~ zyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBF_BFT
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBF_BFT carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `xyx ~ yzy` at the fifth powers ties `x^5` and `y^5`: `col3_TFT_FBF` -/
theorem fifths_tied_TFT_FBF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFT_FBF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xyx ~ yzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFT_FBF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFT_FBF carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `xyx ~ zxz` at the fifth powers ties `x^5` and `y^5`: `col3_TFT_BTB` -/
theorem fifths_tied_TFT_BTB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFT_BTB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cBFT tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xyx ~ zxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFT_BTB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFT_BTB carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `xzx ~ yxy` at the fifth powers ties `x^5` and `y^5`: `col3_TBT_FTF` -/
theorem fifths_tied_TBT_FTF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBT_FTF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xzx ~ yxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBT_FTF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBT_FTF carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzx ~ zyz` at the fifth powers ties `x^5` and `y^5`: `col3_TBT_BFB` -/
theorem fifths_tied_TBT_BFB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBT_BFB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest)
    (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K
    carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzx ~ zyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBT_BFB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBT_BFB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `yxy ~ zyz` at the fifth powers ties `x^5` and `y^5`: `col3_FTF_BFB` -/
theorem fifths_tied_FTF_BFB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FTF_BFB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `yxy ~ zyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTF_BFB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTF_BFB carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yzy ~ zxz` at the fifth powers ties `x^5` and `y^5`: `col3_FBF_BTB` -/
theorem fifths_tied_FBF_BTB
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FBF_BTB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest)
    (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T
    K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yzy ~ zxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBF_BTB
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBF_BTB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yzy ~ zxx` at the fifth powers ties `x^5` and `y^5`: `col3_FBF_BTT` -/
theorem fifths_tied_FBF_BTT
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FBF_BTT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yzy ~ zxx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBF_BTT
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBF_BTT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyx ~ yzz` at the fifth powers ties `x^5` and `y^5`: `col3_TFT_FBB` -/
theorem fifths_tied_TFT_FBB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFT_FBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyx ~ yzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFT_FBB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFT_FBB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyy ~ zxz` at the fifth powers ties `x^5` and `y^5`: `col3_TFF_BTB` -/
theorem fifths_tied_TFF_BTB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFF_BTB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyy ~ zxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFF_BTB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFF_BTB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzx ~ zyy` at the fifth powers ties `x^5` and `y^5`: `col3_TBT_BFF` -/
theorem fifths_tied_TBT_BFF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBT_BFF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cBFT tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzx ~ zyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBT_BFF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBT_BFF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzz ~ yxy` at the fifth powers ties `x^5` and `y^5`: `col3_TBB_FTF` -/
theorem fifths_tied_TBB_FTF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBB_FTF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzz ~ yxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBB_FTF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBB_FTF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yxx ~ zyz` at the fifth powers ties `x^5` and `y^5`: `col3_FTT_BFB` -/
theorem fifths_tied_FTT_BFB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FTT_BFB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cBFT tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yxx ~ zyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTT_BFB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTT_BFB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `xyx ~ zxy` at the fifth powers ties `x^5` and `y^5`: `col3_TFT_BTF` -/
theorem fifths_tied_TFT_BTF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFT_BTF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xyx ~ zxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFT_BTF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFT_BTF carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyz ~ yzy` at the fifth powers ties `x^5` and `y^5`: `col3_TFB_FBF` -/
theorem fifths_tied_TFB_FBF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFB_FBF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest)
    (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T
    K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyz ~ yzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFB_FBF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFB_FBF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzx ~ yxz` at the fifth powers ties `x^5` and `y^5`: `col3_TBT_FTB` -/
theorem fifths_tied_TBT_FTB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBT_FTB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTBF tri F B T K
    carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest)
    meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzx ~ yxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBT_FTB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBT_FTB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzy ~ zyz` at the fifth powers ties `x^5` and `y^5`: `col3_TBF_BFB` -/
theorem fifths_tied_TBF_BFB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBF_BFB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest)
    (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T
    K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzy ~ zyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBF_BFB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBF_BFB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `yxy ~ zyx` at the fifth powers ties `x^5` and `y^5`: `col3_FTF_BFT` -/
theorem fifths_tied_FTF_BFT
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FTF_BFT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `yxy ~ zyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTF_BFT
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTF_BFT carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yzx ~ zxz` at the fifth powers ties `x^5` and `y^5`: `col3_FBT_BTB` -/
theorem fifths_tied_FBT_BTB
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FBT_BTB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTBF tri F B T K
    carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest)
    meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yzx ~ zxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBT_BTB
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBT_BTB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include pullF in
/-- `zxx ~ zxy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_BTT_BTF
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (pullF (tri B B (tri B B B)) (tri T T (tri T T T)) _ _ h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `zxx ~ zxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BTT_BTF
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BTT_BTF pullF h))

include carry pullF pullB eTBF meet nest in
/-- `xyy ~ xyz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TFF_TFB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (pullF (tri T T (tri T T T)) (tri F F
    (tri F F F)) _ _ h)) (Base6.symm meet nest pullF (pullF (tri T T (tri T T T)) (tri F F (tri F F F)) _ _ h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xyy ~ xyz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFF_TFB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFF_TFB carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eTBF meet nest in
/-- `xzy ~ xzz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_TBF_TBB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.trans meet nest pullF (third_fifth carry pullF pullB meet nest eTBF (pullF (tri T T (tri T T T)) (tri B B
    (tri B B B)) _ _ h)) (Base6.symm meet nest pullF (pullF (tri T T (tri T T T)) (tri B B (tri B B B)) _ _ h)))

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `xzy ~ xzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBF_TBB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBF_TBB carry pullF pullB eTBF meet nest
    h))

include carry pullF pullB eFTB meet nest in
/-- `yxx ~ yxz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FTT_FTB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF (pullF (tri F
    F (tri F F F)) (tri T T (tri T T T)) _ _ h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `yxx ~ yxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTT_FTB
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTT_FTB carry pullF pullB eFTB meet nest
    h))

include carry pullF pullB eFTB meet nest in
/-- `yzx ~ yzz` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_FBT_FBB
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Base6.symm meet nest pullF (third_fifth carry pullF pullB meet nest eFTB (Base6.symm meet nest pullF (pullF (tri F
    F (tri F F F)) (tri B B (tri B B B)) _ _ h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `yzx ~ yzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBT_FBB
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBT_FBB carry pullF pullB eFTB meet nest
    h))

include pullF in
/-- `zyx ~ zyy` at the fifth powers ties `x^5` and `y^5`: the two words differ in one place -/
theorem fifths_tied_BFT_BFF
    (h : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (pullF (tri B B (tri B B B)) (tri F F (tri F F F)) _ _ h)

include carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `zyx ~ zyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BFT_BFF
    (h : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BFT_BFF pullF h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyy ~ yxx` at the fifth powers ties `x^5` and `y^5`: `col3_TFF_FTT` -/
theorem fifths_tied_TFF_FTT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFF_FTT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyy ~ yxx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFF_FTT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFF_FTT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzz ~ zxx` at the fifth powers ties `x^5` and `y^5`: `col3_TBB_BTT` -/
theorem fifths_tied_TBB_BTT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBB_BTT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cBFT tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzz ~ zxx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBB_BTT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBB_BTT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yzz ~ zyy` at the fifth powers ties `x^5` and `y^5`: `col3_FBB_BFF` -/
theorem fifths_tied_FBB_BFF
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FBB_BFF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yzz ~ zyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBB_BFF
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBB_BFF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyy ~ yzx` at the fifth powers ties `x^5` and `y^5`: `col3_TFF_FBT` -/
theorem fifths_tied_TFF_FBT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFF_FBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyy ~ yzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFF_FBT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFF_FBT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyz ~ zxx` at the fifth powers ties `x^5` and `y^5`: `col3_TFB_BTT` -/
theorem fifths_tied_TFB_BTT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFB_BTT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyz ~ zxx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFB_BTT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFB_BTT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzy ~ yxx` at the fifth powers ties `x^5` and `y^5`: `col3_TBF_FTT` -/
theorem fifths_tied_TBF_FTT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBF_FTT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzy ~ yxx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBF_FTT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBF_FTT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzz ~ zyx` at the fifth powers ties `x^5` and `y^5`: `col3_TBB_BFT` -/
theorem fifths_tied_TBB_BFT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBB_BFT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzz ~ zyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBB_BFT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBB_BFT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yxz ~ zyy` at the fifth powers ties `x^5` and `y^5`: `col3_FTB_BFF` -/
theorem fifths_tied_FTB_BFF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FTB_BFF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yxz ~ zyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTB_BFF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTB_BFF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yzz ~ zxy` at the fifth powers ties `x^5` and `y^5`: `col3_FBB_BTF` -/
theorem fifths_tied_FBB_BTF
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FBB_BTF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yzz ~ zxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBB_BTF
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBB_BTF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyy ~ yzz` at the fifth powers ties `x^5` and `y^5`: `col3_TFF_FBB` -/
theorem fifths_tied_TFF_FBB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFF_FBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyy ~ yzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFF_FBB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFF_FBB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyy ~ zxx` at the fifth powers ties `x^5` and `y^5`: `col3_TFF_BTT` -/
theorem fifths_tied_TFF_BTT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFF_BTT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyy ~ zxx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFF_BTT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFF_BTT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzz ~ yxx` at the fifth powers ties `x^5` and `y^5`: `col3_TBB_FTT` -/
theorem fifths_tied_TBB_FTT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBB_FTT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cBFT tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzz ~ yxx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBB_FTT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBB_FTT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzz ~ zyy` at the fifth powers ties `x^5` and `y^5`: `col3_TBB_BFF` -/
theorem fifths_tied_TBB_BFF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBB_BFF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cBFT tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzz ~ zyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBB_BFF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBB_BFF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yxx ~ zyy` at the fifth powers ties `x^5` and `y^5`: `col3_FTT_BFF` -/
theorem fifths_tied_FTT_BFF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FTT_BFF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yxx ~ zyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTT_BFF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTT_BFF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yzz ~ zxx` at the fifth powers ties `x^5` and `y^5`: `col3_FBB_BTT` -/
theorem fifths_tied_FBB_BTT
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FBB_BTT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T
    K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yzz ~ zxx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBB_BTT
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBB_BTT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzz ~ yzx` at the fifth powers ties `x^5` and `y^5`: `col3_TBB_FBT` -/
theorem fifths_tied_TBB_FBT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBB_FBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzz ~ yzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBB_FBT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBB_FBT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyy ~ zyx` at the fifth powers ties `x^5` and `y^5`: `col3_TFF_BFT` -/
theorem fifths_tied_TFF_BFT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFF_BFT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyy ~ zyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFF_BFT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFF_BFT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyz ~ zyy` at the fifth powers ties `x^5` and `y^5`: `col3_TFB_BFF` -/
theorem fifths_tied_TFB_BFF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFB_BFF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyz ~ zyy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFB_BFF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFB_BFF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzy ~ yzz` at the fifth powers ties `x^5` and `y^5`: `col3_TBF_FBB` -/
theorem fifths_tied_TBF_FBB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBF_FBB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzy ~ yzz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBF_FBB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBF_FBB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yxx ~ zxy` at the fifth powers ties `x^5` and `y^5`: `col3_FTT_BTF` -/
theorem fifths_tied_FTT_BTF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FTT_BTF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yxx ~ zxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTT_BTF
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTT_BTF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yxz ~ zxx` at the fifth powers ties `x^5` and `y^5`: `col3_FTB_BTT` -/
theorem fifths_tied_FTB_BTT
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FTB_BTT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri
    F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yxz ~ zxx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTB_BTT
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTB_BTT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yxz ~ yzx` at the fifth powers ties `x^5` and `y^5`: `col3_FTB_FBT` -/
theorem fifths_tied_FTB_FBT
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FTB_FBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest)
    (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T
    K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yxz ~ yzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTB_FBT
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTB_FBT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyz ~ xzy` at the fifth powers ties `x^5` and `y^5`: `col3_TFB_TBF` -/
theorem fifths_tied_TFB_TBF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFB_TBF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTBF tri F B T K
    carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest)
    meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyz ~ xzy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFB_TBF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFB_TBF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `zxy ~ zyx` at the fifth powers ties `x^5` and `y^5`: `col3_BTF_BFT` -/
theorem fifths_tied_BTF_BFT
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_BTF_BFT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `zxy ~ zyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_BTF_BFT
    (h : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_BTF_BFT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyz ~ yxz` at the fifth powers ties `x^5` and `y^5`: `col3_TFB_FTB` -/
theorem fifths_tied_TFB_FTB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFB_FTB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyz ~ yxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFB_FTB
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFB_FTB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzy ~ zxy` at the fifth powers ties `x^5` and `y^5`: `col3_TBF_BTF` -/
theorem fifths_tied_TBF_BTF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBF_BTF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T
    K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzy ~ zxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBF_BTF
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBF_BTF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yzx ~ zyx` at the fifth powers ties `x^5` and `y^5`: `col3_FBT_BFT` -/
theorem fifths_tied_FBT_BFT
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FBT_BFT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T
    K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yzx ~ zyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBT_BFT
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBT_BFT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyz ~ yzx` at the fifth powers ties `x^5` and `y^5`: `col3_TFB_FBT` -/
theorem fifths_tied_TFB_FBT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFB_FBT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTBF tri F B T K
    carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest)
    meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyz ~ yzx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFB_FBT
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFB_FBT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xyz ~ zxy` at the fifth powers ties `x^5` and `y^5`: `col3_TFB_BTF` -/
theorem fifths_tied_TFB_BTF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TFB_BTF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T
    K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T K carry pullF pullB eTBF eFBT meet
    nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xyz ~ zxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TFB_BTF
    (h : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TFB_BTF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `xzy ~ yxz` at the fifth powers ties `x^5` and `y^5`: `col3_TBF_FTB` -/
theorem fifths_tied_TBF_FTB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBF_FTB (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest)
    (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T
    K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `xzy ~ yxz` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBF_FTB
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBF_FTB carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `xzy ~ zyx` at the fifth powers ties `x^5` and `y^5`: `col3_TBF_BFT` -/
theorem fifths_tied_TBF_BFT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_TBF_BFT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cFTB tri F B T K carry pullF pullB eBTF eFTB meet nest) (Spine.FrameFifths.cTFB tri F B T K
    carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF
    meet nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `xzy ~ zyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_TBF_BFT
    (h : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri F F (tri F F F)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_TBF_BFT carry pullF pullB eBTF eFTB eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yxz ~ zyx` at the fifth powers ties `x^5` and `y^5`: `col3_FTB_BFT` -/
theorem fifths_tied_FTB_BFT
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FTB_BFT (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cBTF tri F B T K carry pullF pullB eBTF eFTB meet nest)
    (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T
    K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yxz ~ zyx` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FTB_BFT
    (h : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri B B (tri B B B)))
      (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri T T (tri T T T)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FTB_BFT carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yzx ~ zxy` at the fifth powers ties `x^5` and `y^5`: `col3_FBT_BTF` -/
theorem fifths_tied_FBT_BTF
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K (tri T T (tri T T T)) (tri F F (tri F F F)) :=
  (Collapse.Six.col3_FBT_BTF (F := (tri F F (tri F F F))) (B := (tri B B (tri B B B))) (T := (tri T T (tri T T T)))
    carry pullF pullB (Spine.FrameFifths.cTFB tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest)
    (Spine.FrameFifths.cBFT tri F B T K carry pullF pullB eBTF eFTB eTBF meet nest) (Spine.FrameFifths.cTBF tri F B T
    K carry pullF pullB eTBF eFBT meet nest) (Spine.FrameFifths.cFBT tri F B T K carry pullF pullB eTBF eFBT meet
    nest) meet nest h)

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yzx ~ zxy` at the fifth powers ties `x` and `y` -/
theorem letters_tied_FBT_BTF
    (h : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri T T (tri T T T)))
      (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri F F (tri F F F)))) :
    K T F :=
  (fifth_powers_TF carry pullF pullB eBTF eBFT eTBF meet nest (fifths_tied_FBT_BTF carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))

end Lines
end CollapseAtFifths
end Tristar3
