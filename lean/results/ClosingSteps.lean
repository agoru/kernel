module

prelude
public import Any3
public import Base6
public import SpineSix
public import MetaClose
public import ClosingPairs

/-! A closing at length three gives another. `ClosingPairs` ties each of 108 pairs of words of three letters to one of four
closings, both ways. Here one pair gives the same pair at the letters renamed (`x_y_of_u_v`): the cube of a letter exchanges
the other two, `aaa.b ~ c.aaa`, so it carries a tie of two words, forward or back (`cube_carries`, `cube_carries_back`), and
a renaming is one cube or two. And of the four closings, the squares `yy.w ~ zz.w` give the cube `yyy ~ zxz` and the word
turned `yzx ~ xzy`, the cube gives the braid `yzy ~ zyz`, and the braid gives that the squares of `y` and `z` pass each
other. The first rules hold at every word. At `yyz ~ zxx` two steps are written without a cube that carries, by the squares
of `x` and `z`, which pass each other. Two steps stand twice, with the two sides exchanged: the two theorems take different
exchanges, and neither has those of the other.

The last theorems, from `squares_FB_of_squares_FT` on, are closings that `ClosingPairs` states too, here over other
exchanges. Any three of the six exchanges but the two cyclic threes give the other three (`Any3`), so a theorem of
`ClosingPairs` holds over any of these; and where one or two exchanges are enough, the proof is written with these alone. -/

@[expose] public section

namespace Tristar3
namespace ClosingSteps

section Lines
variable {Word : Type} {tri : Word → Word → Word → Word} {F B T t : Word} {K : Word → Word → Prop}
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
/-- the cube of a word `a` carries a tie of two words of three: where `aaa.u ~ u'.aaa` and the same at the five others,
`ucw ~ pqr` gives `u'c'w' ~ p'q'r'` -/
theorem cube_carries {a u c w p q r u' c' w' p' q' r' t1 t2 t3 t4 t5 t6 : Word}
    (hu : K (tri a a (tri a u t1)) (tri u' a (tri a a t1))) (hc : K (tri a a (tri a c t2)) (tri c' a (tri a a t2)))
    (hw : K (tri a a (tri a w t3)) (tri w' a (tri a a t3))) (hp : K (tri a a (tri a p t4)) (tri p' a (tri a a t4)))
    (hq : K (tri a a (tri a q t5)) (tri q' a (tri a a t5))) (hr : K (tri a a (tri a r t6)) (tri r' a (tri a a t6)))
    (h : K (tri u c w) (tri p q r)) : K (tri u' c' w') (tri p' q' r') :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest hu hc hw a)
    (Spine.Six.conj_tri carry pullF pullB meet nest hp hq hr a) h)

include carry pullF pullB meet nest in
/-- the same, back: `u'c'w' ~ p'q'r'` gives `ucw ~ pqr` -/
theorem cube_carries_back {a u c w p q r u' c' w' p' q' r' t1 t2 t3 t4 t5 t6 : Word}
    (hu : K (tri a a (tri a u t1)) (tri u' a (tri a a t1))) (hc : K (tri a a (tri a c t2)) (tri c' a (tri a a t2)))
    (hw : K (tri a a (tri a w t3)) (tri w' a (tri a a t3))) (hp : K (tri a a (tri a p t4)) (tri p' a (tri a a t4)))
    (hq : K (tri a a (tri a q t5)) (tri q' a (tri a a t5))) (hr : K (tri a a (tri a r t6)) (tri r' a (tri a a t6)))
    (h : K (tri u' c' w') (tri p' q' r')) : K (tri u c w) (tri p q r) :=
  (Spine.Six.midpull carry pullF pullB meet nest (pullF a a _ _ (Base6.trans meet nest pullF (Spine.Six.conj_tri carry
    pullF pullB meet nest hu hc hw a) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest a (tri a
    a a) h) (Base6.symm meet nest pullF (Spine.Six.conj_tri carry pullF pullB meet nest hp hq hr a))))))

include carry pullF pullB meet nest in
/-- the squares of two words tied in front of one word are tied behind every word -/
theorem squares_behind {u v t : Word} (h : K (tri u u t) (tri v v t)) (w : Word) : K (tri w u u) (tri w v v) :=
  Spine.Six.flip2FB carry pullF pullB meet nest h w

include carry pullF pullB meet nest in
/-- two words that pass each other in front of one word pass each other behind every word -/
theorem passing_behind {u v t : Word} (h : K (tri u v t) (tri v u t)) (w : Word) : K (tri w u v) (tri w v u) :=
  Spine.Six.flip2FB carry pullF pullB meet nest h w

include carry pullF pullB meet nest in
/-- two words that pass each other in front of one word pass each other in front of every word -/
theorem passing_front {u v t : Word} (h : K (tri u v t) (tri v u t)) (w : Word) : K (tri u v w) (tri v u w) :=
  Spine.Six.tail2 carry pullF pullB meet nest h w

include carry pullF pullB meet nest in
/-- two words that braid with `x`, `uxu ~ xux` and `vxv ~ xvx`, are tied where `uxu ~ vxv` -/
theorem braided_tied {u v x : Word} (h : K (tri u x u) (tri v x v)) (hu : K (tri u x u) (tri x u x))
    (hv : K (tri v x v) (tri x v x)) : K u v :=
  (Spine.Six.midpull carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.symm meet nest pullF hu)
    (Base6.trans meet nest pullF h hv)))

include carry pullF pullB meet nest in
/-- the front and the cube of a clause name its last word: `pqqq.w` tied to `qqqr.w` and to `qqqr'.w` ties `r` and `r'` -/
theorem last_unique {p q r r' w : Word} (h : K (tri p q (tri q q w)) (tri q q (tri q r w)))
    (h' : K (tri p q (tri q q w)) (tri q q (tri q r' w))) : K r r' :=
  (Spine.Six.midpull carry pullF pullB meet nest (pullF q q _ _ (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF h) h')))

include carry pullF pullB meet nest in
/-- the squares of `z` and `y` tied in front of one word: those of `y` and `z` are, in front of every word -/
theorem squares_exchanged (h : K (tri B B t) (tri F F t)) (w : Word) : K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (Spine.Six.tail2 carry pullF pullB meet nest h w))

include carry pullF pullB eBFT meet nest in
/-- `yyy ~ yzz` gives `yyy ~ yxx`, carried by `yyy` -/
theorem FFF_FTT_of_FFF_FBB (h : K (tri F F F) (tri F B B)) : K (tri F F F) (tri F T T) :=
  (cube_carries_back carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet
    nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF
    (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eBFT) h)

include carry pullF pullB eFBT meet nest in
/-- `yyy ~ yzz` gives `xxx ~ xzz`, carried by `zzz` -/
theorem TTT_TBB_of_FFF_FBB (h : K (tri F F F) (tri F B B)) : K (tri T T T) (tri T B B) :=
  (cube_carries_back carry pullF pullB meet nest (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eFBT)
    (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B
    B))) (Base6.refl meet nest pullF (tri B B (tri B B B))) h)

include carry pullF pullB eBTF eFTB meet nest in
/-- `yyy ~ yzz` gives `zzz ~ zyy`, carried by `xxx` -/
theorem BBB_BFF_of_FFF_FBB (h : K (tri F F F) (tri F B B)) : K (tri B B B) (tri B F F) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF)
    (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eFTB) (Base6.symm
    meet nest pullF eFTB) h)

include carry pullF pullB eBFT eTBF eFBT meet nest in
/-- `yyy ~ yzz` gives `xxx ~ xyy`, carried by `yyy` and `zzz` -/
theorem TTT_TFF_of_FFF_FBB (h : K (tri F F F) (tri F B B)) : K (tri T T T) (tri T F F) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF)
    (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eFBT) (Base6.symm
    meet nest pullF eFBT) (cube_carries_back carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F
    F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F)))
    (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF
    eBFT) h))

include carry pullF pullB eFTB eBFT meet nest in
/-- `yyy ~ yzz` gives `zzz ~ zxx`, carried by `yyy` and `xxx` -/
theorem BBB_BTT_of_FFF_FBB (h : K (tri F F F) (tri F B B)) : K (tri B B B) (tri B T T) :=
  (cube_carries_back carry pullF pullB meet nest (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eFTB)
    (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eFTB) (Base6.refl meet nest pullF (tri T T (tri T T
    T))) (Base6.refl meet nest pullF (tri T T (tri T T T))) (cube_carries_back carry pullF pullB meet nest (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest
    pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT)
    (Base6.symm meet nest pullF eBFT) h))

include carry pullF pullB eBFT meet nest in
/-- `yyz ~ zyy` gives `yyx ~ xyy`, carried by `yyy` -/
theorem FFT_TFF_of_FFB_BFF (h : K (tri F F B) (tri B F F)) : K (tri F F T) (tri T F F) :=
  (cube_carries_back carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet
    nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eBFT) (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) h)

include carry pullF pullB eFBT meet nest in
/-- `yyz ~ zyy` gives `xxz ~ zxx`, carried by `zzz` -/
theorem TTB_BTT_of_FFB_BFF (h : K (tri F F B) (tri B F F)) : K (tri T T B) (tri B T T) :=
  (cube_carries_back carry pullF pullB meet nest (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eFBT)
    (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm
    meet nest pullF eFBT) (Base6.symm meet nest pullF eFBT) h)

include carry pullF pullB eBTF eFTB meet nest in
/-- `yyz ~ zyy` gives `zzy ~ yzz`, carried by `xxx` -/
theorem BBF_FBB_of_FFB_BFF (h : K (tri F F B) (tri B F F)) : K (tri B B F) (tri F B B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF)
    (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eBTF) (Base6.symm
    meet nest pullF eBTF) h)

include carry pullF pullB eBFT eTBF eFBT meet nest in
/-- `yyz ~ zyy` gives `xxy ~ yxx`, carried by `yyy` and `zzz` -/
theorem TTF_FTT_of_FFB_BFF (h : K (tri F F B) (tri B F F)) : K (tri T T F) (tri F T T) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF)
    (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eTBF) (Base6.symm
    meet nest pullF eTBF) (cube_carries_back carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F
    F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest
    pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F)))
    h))

include carry pullF pullB eFTB eBFT meet nest in
/-- `yyz ~ zyy` gives `zzx ~ xzz`, carried by `yyy` and `xxx` -/
theorem BBT_TBB_of_FFB_BFF (h : K (tri F F B) (tri B F F)) : K (tri B B T) (tri T B B) :=
  (cube_carries_back carry pullF pullB meet nest (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eFTB)
    (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm
    meet nest pullF eFTB) (Base6.symm meet nest pullF eFTB) (cube_carries_back carry pullF pullB meet nest (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest
    pullF eBFT) (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet
    nest pullF (tri F F (tri F F F))) h))

include carry pullF pullB eTFB eBFT meet nest in
/-- `yyz ~ xxz` gives `yyx ~ zzx`, carried by `yyy` -/
theorem FFT_BBT_of_FFB_TTB (h : K (tri F F B) (tri T T B)) : K (tri F F T) (tri B B T) :=
  (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest
    pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) (Base6.symm meet
    nest pullF eBFT) (Base6.symm meet nest pullF eTFB) h)

include pullF meet nest in
/-- `yyz ~ xxz` gives `xxz ~ yyz`, its two words exchanged -/
theorem TTB_FFB_of_FFB_TTB (h : K (tri F F B) (tri T T B)) : K (tri T T B) (tri F F B) :=
  (Base6.symm meet nest pullF h)

include carry pullF pullB eBTF eFTB meet nest in
/-- `yyz ~ xxz` gives `zzy ~ xxy`, carried by `xxx` -/
theorem BBF_TTF_of_FFB_TTB (h : K (tri F F B) (tri T T B)) : K (tri B B F) (tri T T F) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF)
    (Base6.symm meet nest pullF eFTB) (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.refl meet nest pullF
    (tri T T (tri T T T))) (Base6.symm meet nest pullF eFTB) h)

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `yyz ~ xxz` gives `xxy ~ zzy`, carried by `yyy` and `zzz` -/
theorem TTF_BBF_of_FFB_TTB (h : K (tri F F B) (tri T T B)) : K (tri T T F) (tri B B F) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF)
    (Base6.symm meet nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.refl meet nest pullF
    (tri B B (tri B B B))) (Base6.symm meet nest pullF eFBT) (cube_carries carry pullF pullB meet nest (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest
    pullF eTFB) (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eTFB)
    h))

include carry pullF pullB eTFB eBFT meet nest in
/-- `yyy ~ zyx` gives `yyy ~ xyz`, carried by `yyy` -/
theorem FFF_TFB_of_FFF_BFT (h : K (tri F F F) (tri B F T)) : K (tri F F F) (tri T F B) :=
  (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest
    pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB)
    (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) h)

include carry pullF pullB eTBF eFBT meet nest in
/-- `yyy ~ zyx` gives `xxx ~ zxy`, carried by `zzz` -/
theorem TTT_BTF_of_FFF_BFT (h : K (tri F F F) (tri B F T)) : K (tri T T T) (tri B T F) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF)
    (Base6.symm meet nest pullF eTBF) (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF
    eTBF) (Base6.symm meet nest pullF eFBT) h)

include carry pullF pullB eBTF eFTB meet nest in
/-- `yyy ~ zyx` gives `zzz ~ yzx`, carried by `xxx` -/
theorem BBB_FBT_of_FFF_BFT (h : K (tri F F F) (tri B F T)) : K (tri B B B) (tri F B T) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF)
    (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eBTF) (Base6.refl
    meet nest pullF (tri T T (tri T T T))) h)

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `yyy ~ zyx` gives `xxx ~ yxz`, carried by `yyy` and `zzz` -/
theorem TTT_FTB_of_FFF_BFT (h : K (tri F F F) (tri B F T)) : K (tri T T T) (tri F T B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF)
    (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eTBF) (Base6.refl
    meet nest pullF (tri B B (tri B B B))) (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri
    F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F
    F))) (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest
    pullF eBFT) h))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `yyy ~ zyx` gives `zzz ~ xzy`, carried by `yyy` and `xxx` -/
theorem BBB_TBF_of_FFF_BFT (h : K (tri F F F) (tri B F T)) : K (tri B B B) (tri T B F) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF)
    (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm meet nest pullF
    eBTF) (Base6.symm meet nest pullF eFTB) (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri
    F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F
    F))) (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest
    pullF eBFT) h))

include carry pullF pullB eTFB eBFT meet nest in
/-- `yzy ~ yxz` gives `yxy ~ yzx`, carried by `yyy` -/
theorem FTF_FBT_of_FBF_FTB (h : K (tri F B F) (tri F T B)) : K (tri F T F) (tri F B T) :=
  (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest
    pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F)))
    (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eTFB) h)

include carry pullF pullB eTBF eFBT meet nest in
/-- `yzy ~ yxz` gives `xzx ~ xyz`, carried by `zzz` -/
theorem TBT_TFB_of_FBF_FTB (h : K (tri F B F) (tri F T B)) : K (tri T B T) (tri T F B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.refl meet nest pullF (tri B B
    (tri B B B))) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF
    eFBT) (Base6.refl meet nest pullF (tri B B (tri B B B))) h)

include carry pullF pullB eBTF eFTB meet nest in
/-- `yzy ~ yxz` gives `zyz ~ zxy`, carried by `xxx` -/
theorem BFB_BTF_of_FBF_FTB (h : K (tri F B F) (tri F T B)) : K (tri B F B) (tri B T F) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eFTB)
    (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest pullF (tri T T (tri T T
    T))) (Base6.symm meet nest pullF eFTB) h)

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `yzy ~ yxz` gives `xyx ~ xzy`, carried by `yyy` and `zzz` -/
theorem TFT_TBF_of_FBF_FTB (h : K (tri F B F) (tri F T B)) : K (tri T F T) (tri T B F) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eFBT)
    (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF) (Base6.refl meet nest pullF (tri B B (tri B B
    B))) (Base6.symm meet nest pullF eFBT) (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri
    F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eTFB) h))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `yzy ~ yxz` gives `zxz ~ zyx`, carried by `yyy` and `xxx` -/
theorem BTB_BFT_of_FBF_FTB (h : K (tri F B F) (tri F T B)) : K (tri B T B) (tri B F T) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest pullF (tri T T
    (tri T T T))) (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF
    eFTB) (Base6.refl meet nest pullF (tri T T (tri T T T))) (cube_carries carry pullF pullB meet nest (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri
    F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) (Base6.symm meet
    nest pullF eTFB) h))

include carry pullF pullB eTFB eBFT meet nest in
/-- `yyz ~ yzx` gives `yyx ~ yxz`, carried by `yyy` -/
theorem FFT_FTB_of_FFB_FBT (h : K (tri F F B) (tri F B T)) : K (tri F F T) (tri F T B) :=
  (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest
    pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F)))
    (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) h)

include carry pullF pullB eTBF eFBT meet nest in
/-- `yyz ~ yzx` gives `xxz ~ xzy`, carried by `zzz` -/
theorem TTB_TBF_of_FFB_FBT (h : K (tri F F B) (tri F B T)) : K (tri T T B) (tri T B F) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF)
    (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eTBF) (Base6.refl meet nest pullF
    (tri B B (tri B B B))) (Base6.symm meet nest pullF eFBT) h)

include carry pullF pullB eBTF eFTB meet nest in
/-- `yyz ~ yzx` gives `zzy ~ zyx`, carried by `xxx` -/
theorem BBF_BFT_of_FFB_FBT (h : K (tri F F B) (tri F B T)) : K (tri B B F) (tri B F T) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF)
    (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eFTB) (Base6.refl
    meet nest pullF (tri T T (tri T T T))) h)

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `yyz ~ yzx` gives `xxy ~ xyz`, carried by `yyy` and `zzz` -/
theorem TTF_TFB_of_FFB_FBT (h : K (tri F F B) (tri F B T)) : K (tri T T F) (tri T F B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF)
    (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eFBT) (Base6.refl
    meet nest pullF (tri B B (tri B B B))) (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri
    F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) h))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `yyz ~ yzx` gives `zzx ~ zxy`, carried by `yyy` and `xxx` -/
theorem BBT_BTF_of_FFB_FBT (h : K (tri F F B) (tri F B T)) : K (tri B B T) (tri B T F) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF)
    (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest pullF
    (tri T T (tri T T T))) (Base6.symm meet nest pullF eFTB) (cube_carries carry pullF pullB meet nest (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest
    pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.symm meet
    nest pullF eBFT) h))

include carry pullF pullB eTFB eBFT meet nest in
/-- `yyz ~ yxy` gives `yyx ~ yzy`, carried by `yyy` -/
theorem FFT_FBF_of_FFB_FTF (h : K (tri F F B) (tri F T F)) : K (tri F F T) (tri F B F) :=
  (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest
    pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F)))
    (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri F F F))) h)

include carry pullF pullB eTBF eFBT meet nest in
/-- `yyz ~ yxy` gives `xxz ~ xyx`, carried by `zzz` -/
theorem TTB_TFT_of_FFB_FTF (h : K (tri F F B) (tri F T F)) : K (tri T T B) (tri T F T) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF)
    (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF
    eFBT) (Base6.symm meet nest pullF eTBF) h)

include carry pullF pullB eBTF eFTB meet nest in
/-- `yyz ~ yxy` gives `zzy ~ zxz`, carried by `xxx` -/
theorem BBF_BTB_of_FFB_FTF (h : K (tri F F B) (tri F T F)) : K (tri B B F) (tri B T B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF)
    (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest pullF (tri T T (tri T T
    T))) (Base6.symm meet nest pullF eBTF) h)

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `yyz ~ yxy` gives `xxy ~ xzx`, carried by `yyy` and `zzz` -/
theorem TTF_TBT_of_FFB_FTF (h : K (tri F F B) (tri F T F)) : K (tri T T F) (tri T B T) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF)
    (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eTBF) (Base6.refl meet nest pullF (tri B B (tri B B
    B))) (Base6.symm meet nest pullF eTBF) (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri
    F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri
    F F F))) h))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `yyz ~ yxy` gives `zzx ~ zyz`, carried by `yyy` and `xxx` -/
theorem BBT_BFB_of_FFB_FTF (h : K (tri F F B) (tri F T F)) : K (tri B B T) (tri B F B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF)
    (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF
    eFTB) (Base6.symm meet nest pullF eBTF) (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri
    F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri
    F F F))) h))

include carry pullF pullB eTFB eBFT meet nest in
/-- `yyz ~ xyx` gives `yyx ~ zyz`, carried by `yyy` -/
theorem FFT_BFB_of_FFB_TFT (h : K (tri F F B) (tri T F T)) : K (tri F F T) (tri B F B) :=
  (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest
    pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) (Base6.refl meet
    nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) h)

include carry pullF pullB eTBF eFBT meet nest in
/-- `yyz ~ xyx` gives `xxz ~ yxy`, carried by `zzz` -/
theorem TTB_FTF_of_FFB_TFT (h : K (tri F F B) (tri T F T)) : K (tri T T B) (tri F T F) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF)
    (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF
    eTBF) (Base6.symm meet nest pullF eFBT) h)

include carry pullF pullB eBTF eFTB meet nest in
/-- `yyz ~ xyx` gives `zzy ~ xzx`, carried by `xxx` -/
theorem BBF_TBT_of_FFB_TFT (h : K (tri F F B) (tri T F T)) : K (tri B B F) (tri T B T) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF)
    (Base6.symm meet nest pullF eFTB) (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm meet nest pullF
    eBTF) (Base6.refl meet nest pullF (tri T T (tri T T T))) h)

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `yyz ~ xyx` gives `xxy ~ zxz`, carried by `yyy` and `zzz` -/
theorem TTF_BTB_of_FFB_TFT (h : K (tri F F B) (tri T F T)) : K (tri T T F) (tri B T B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF)
    (Base6.symm meet nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF
    eTBF) (Base6.refl meet nest pullF (tri B B (tri B B B))) (cube_carries carry pullF pullB meet nest (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest
    pullF eTFB) (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet
    nest pullF eBFT) h))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `yyz ~ xyx` gives `zzx ~ yzy`, carried by `yyy` and `xxx` -/
theorem BBT_FBF_of_FFB_TFT (h : K (tri F F B) (tri T F T)) : K (tri B B T) (tri F B F) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF)
    (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF
    eBTF) (Base6.symm meet nest pullF eFTB) (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri
    F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.symm
    meet nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) h))

include carry pullF pullB eBFT meet nest in
/-- `yyy ~ zzy` gives `yyy ~ xxy`, carried by `yyy` -/
theorem FFF_TTF_of_FFF_BBF (h : K (tri F F F) (tri B B F)) : K (tri F F F) (tri T T F) :=
  (cube_carries_back carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet
    nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF
    eBFT) (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri F F F))) h)

include carry pullF pullB eFBT meet nest in
/-- `yyy ~ zzy` gives `xxx ~ zzx`, carried by `zzz` -/
theorem TTT_BBT_of_FFF_BBF (h : K (tri F F F) (tri B B F)) : K (tri T T T) (tri B B T) :=
  (cube_carries_back carry pullF pullB meet nest (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eFBT)
    (Base6.symm meet nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.refl meet nest pullF
    (tri B B (tri B B B))) (Base6.symm meet nest pullF eFBT) h)

include carry pullF pullB eBTF eFTB meet nest in
/-- `yyy ~ zzy` gives `zzz ~ yyz`, carried by `xxx` -/
theorem BBB_FFB_of_FFF_BBF (h : K (tri F F F) (tri B B F)) : K (tri B B B) (tri F F B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF)
    (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eFTB) (Base6.symm
    meet nest pullF eBTF) h)

include carry pullF pullB eBFT eTBF eFBT meet nest in
/-- `yyy ~ zzy` gives `xxx ~ yyx`, carried by `yyy` and `zzz` -/
theorem TTT_FFT_of_FFF_BBF (h : K (tri F F F) (tri B B F)) : K (tri T T T) (tri F F T) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF)
    (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eFBT) (Base6.symm
    meet nest pullF eTBF) (cube_carries_back carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F
    F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F)))
    (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri F F
    F))) h))

include carry pullF pullB eFTB eBFT meet nest in
/-- `yyy ~ zzy` gives `zzz ~ xxz`, carried by `yyy` and `xxx` -/
theorem BBB_TTB_of_FFF_BBF (h : K (tri F F F) (tri B B F)) : K (tri B B B) (tri T T B) :=
  (cube_carries_back carry pullF pullB meet nest (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eFTB)
    (Base6.symm meet nest pullF eFTB) (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.refl meet nest pullF
    (tri T T (tri T T T))) (Base6.symm meet nest pullF eFTB) (cube_carries_back carry pullF pullB meet nest
    (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eBFT)
    (Base6.refl meet nest pullF (tri F F (tri F F F))) h))

include carry pullF pullB eTFB eBFT meet nest in
/-- `zyy ~ zxx` gives `xyy ~ xzz`, carried by `yyy` -/
theorem TFF_TBB_of_BFF_BTT (h : K (tri B F F) (tri B T T)) : K (tri T F F) (tri T B B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F
    (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.symm
    meet nest pullF eBFT) (Base6.symm meet nest pullF eBFT) h)

include pullF meet nest in
/-- `zyy ~ zxx` gives `zxx ~ zyy`, its two words exchanged -/
theorem BTT_BFF_of_BFF_BTT (h : K (tri B F F) (tri B T T)) : K (tri B T T) (tri B F F) :=
  (Base6.symm meet nest pullF h)

include carry pullF pullB eBTF eFTB meet nest in
/-- `zyy ~ zxx` gives `yzz ~ yxx`, carried by `xxx` -/
theorem FBB_FTT_of_BFF_BTT (h : K (tri B F F) (tri B T T)) : K (tri F B B) (tri F T T) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eBTF)
    (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eFTB) (Base6.refl meet nest pullF (tri T T (tri T T
    T))) (Base6.refl meet nest pullF (tri T T (tri T T T))) h)

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `zyy ~ zxx` gives `yxx ~ yzz`, carried by `yyy` and `zzz` -/
theorem FTT_FBB_of_BFF_BTT (h : K (tri B F F) (tri B T T)) : K (tri F T T) (tri F B B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eTBF)
    (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B
    B))) (Base6.refl meet nest pullF (tri B B (tri B B B))) (cube_carries carry pullF pullB meet nest (Base6.symm meet
    nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F
    F))) (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eBFT) h))

include carry pullF pullB eTFB eBFT meet nest in
/-- `yzy ~ zxy` gives `yxy ~ xzy`, carried by `yyy` -/
theorem FTF_TBF_of_FBF_BTF (h : K (tri F B F) (tri B T F)) : K (tri F T F) (tri T B F) :=
  (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest
    pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.symm meet
    nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri F F F))) h)

include carry pullF pullB eTBF eFBT meet nest in
/-- `yzy ~ zxy` gives `xzx ~ zyx`, carried by `zzz` -/
theorem TBT_BFT_of_FBF_BTF (h : K (tri F B F) (tri B T F)) : K (tri T B T) (tri B F T) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.refl meet nest pullF (tri B B
    (tri B B B))) (Base6.symm meet nest pullF eTBF) (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm
    meet nest pullF eFBT) (Base6.symm meet nest pullF eTBF) h)

include carry pullF pullB eBTF eFTB meet nest in
/-- `yzy ~ zxy` gives `zyz ~ yxz`, carried by `xxx` -/
theorem BFB_FTB_of_FBF_BTF (h : K (tri F B F) (tri B T F)) : K (tri B F B) (tri F T B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eFTB)
    (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eFTB) (Base6.refl meet nest pullF (tri T T (tri T T
    T))) (Base6.symm meet nest pullF eBTF) h)

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `yzy ~ zxy` gives `xyx ~ yzx`, carried by `yyy` and `zzz` -/
theorem TFT_FBT_of_FBF_BTF (h : K (tri F B F) (tri B T F)) : K (tri T F T) (tri F B T) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eFBT)
    (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B
    B))) (Base6.symm meet nest pullF eTBF) (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri
    F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm
    meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri F F F))) h))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `yzy ~ zxy` gives `zxz ~ xyz`, carried by `yyy` and `xxx` -/
theorem BTB_TFB_of_FBF_BTF (h : K (tri F B F) (tri B T F)) : K (tri B T B) (tri T F B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest pullF (tri T T
    (tri T T T))) (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm
    meet nest pullF eFTB) (Base6.symm meet nest pullF eBTF) (cube_carries carry pullF pullB meet nest (Base6.refl meet
    nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F
    F))) (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri
    F F F))) h))

include carry pullF pullB eTFB eBFT meet nest in
/-- `zyy ~ xzy` gives `xyy ~ zxy`, carried by `yyy` -/
theorem TFF_BTF_of_BFF_TBF (h : K (tri B F F) (tri T B F)) : K (tri T F F) (tri B T F) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F
    (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) (Base6.symm
    meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) h)

include carry pullF pullB eTBF eFBT meet nest in
/-- `zyy ~ xzy` gives `zxx ~ yzx`, carried by `zzz` -/
theorem BTT_FBT_of_BFF_TBF (h : K (tri B F F) (tri T B F)) : K (tri B T T) (tri F B T) :=
  (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest
    pullF eTBF) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eFBT) (Base6.refl meet nest pullF (tri B
    B (tri B B B))) (Base6.symm meet nest pullF eTBF) h)

include carry pullF pullB eBTF eFTB meet nest in
/-- `zyy ~ xzy` gives `yzz ~ xyz`, carried by `xxx` -/
theorem FBB_TFB_of_BFF_TBF (h : K (tri B F F) (tri T B F)) : K (tri F B B) (tri T F B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eBTF)
    (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm meet nest pullF
    eFTB) (Base6.symm meet nest pullF eBTF) h)

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `zyy ~ xzy` gives `yxx ~ zyx`, carried by `yyy` and `zzz` -/
theorem FTT_BFT_of_BFF_TBF (h : K (tri B F F) (tri T B F)) : K (tri F T T) (tri B F T) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eTBF)
    (Base6.symm meet nest pullF eTBF) (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF
    eFBT) (Base6.symm meet nest pullF eTBF) (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF
    eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F)))
    (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F
    F))) h))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `zyy ~ xzy` gives `xzz ~ yxz`, carried by `yyy` and `xxx` -/
theorem TBB_FTB_of_BFF_TBF (h : K (tri B F F) (tri T B F)) : K (tri T B B) (tri F T B) :=
  (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm meet nest
    pullF eBTF) (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eFTB) (Base6.refl meet nest pullF (tri T
    T (tri T T T))) (Base6.symm meet nest pullF eBTF) (cube_carries carry pullF pullB meet nest (Base6.symm meet nest
    pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F)))
    (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F
    F))) h))

include carry pullF pullB eTFB eBFT meet nest in
/-- `zyy ~ yxy` gives `xyy ~ yzy`, carried by `yyy` -/
theorem TFF_FBF_of_BFF_FTF (h : K (tri B F F) (tri F T F)) : K (tri T F F) (tri F B F) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F
    (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F
    F))) (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri F F F))) h)

include carry pullF pullB eTBF eFBT meet nest in
/-- `zyy ~ yxy` gives `zxx ~ xyx`, carried by `zzz` -/
theorem BTT_TFT_of_BFF_FTF (h : K (tri B F F) (tri F T F)) : K (tri B T T) (tri T F T) :=
  (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest
    pullF eTBF) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eFBT)
    (Base6.symm meet nest pullF eTBF) h)

include carry pullF pullB eBTF eFTB meet nest in
/-- `zyy ~ yxy` gives `yzz ~ zxz`, carried by `xxx` -/
theorem FBB_BTB_of_BFF_FTF (h : K (tri B F F) (tri F T F)) : K (tri F B B) (tri B T B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eBTF)
    (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest pullF (tri T T (tri T T
    T))) (Base6.symm meet nest pullF eBTF) h)

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `zyy ~ yxy` gives `yxx ~ xzx`, carried by `yyy` and `zzz` -/
theorem FTT_TBT_of_BFF_FTF (h : K (tri B F F) (tri F T F)) : K (tri F T T) (tri T B T) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eTBF)
    (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF) (Base6.refl meet nest pullF (tri B B (tri B B
    B))) (Base6.symm meet nest pullF eTBF) (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB)
    (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri
    F F F))) h))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `zyy ~ yxy` gives `xzz ~ zyz`, carried by `yyy` and `xxx` -/
theorem TBB_BFB_of_BFF_FTF (h : K (tri B F F) (tri F T F)) : K (tri T B B) (tri B F B) :=
  (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm meet nest
    pullF eBTF) (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eFTB)
    (Base6.symm meet nest pullF eBTF) (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB)
    (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri
    F F F))) h))

include carry pullF pullB eTFB eBFT meet nest in
/-- `zyy ~ xyx` gives `xyy ~ zyz`, carried by `yyy` -/
theorem TFF_BFB_of_BFF_TFT (h : K (tri B F F) (tri T F T)) : K (tri T F F) (tri B F B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F
    (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) h)

include carry pullF pullB eTBF eFBT meet nest in
/-- `zyy ~ xyx` gives `zxx ~ yxy`, carried by `zzz` -/
theorem BTT_FTF_of_BFF_TFT (h : K (tri B F F) (tri T F T)) : K (tri B T T) (tri F T F) :=
  (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest
    pullF eTBF) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eTBF)
    (Base6.symm meet nest pullF eFBT) h)

include carry pullF pullB eBTF eFTB meet nest in
/-- `zyy ~ xyx` gives `yzz ~ xzx`, carried by `xxx` -/
theorem FBB_TBT_of_BFF_TFT (h : K (tri B F F) (tri T F T)) : K (tri F B B) (tri T B T) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eBTF)
    (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm meet nest pullF
    eBTF) (Base6.refl meet nest pullF (tri T T (tri T T T))) h)

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `zyy ~ xyx` gives `yxx ~ zxz`, carried by `yyy` and `zzz` -/
theorem FTT_BTB_of_BFF_TFT (h : K (tri B F F) (tri T F T)) : K (tri F T T) (tri B T B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eTBF)
    (Base6.symm meet nest pullF eTBF) (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF
    eTBF) (Base6.refl meet nest pullF (tri B B (tri B B B))) (cube_carries carry pullF pullB meet nest (Base6.symm
    meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri
    F F F))) (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet
    nest pullF eBFT) h))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `zyy ~ xyx` gives `xzz ~ yzy`, carried by `yyy` and `xxx` -/
theorem TBB_FBF_of_BFF_TFT (h : K (tri B F F) (tri T F T)) : K (tri T B B) (tri F B F) :=
  (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm meet nest
    pullF eBTF) (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eBTF)
    (Base6.symm meet nest pullF eFTB) (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB)
    (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm
    meet nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) h))

include carry pullF pullB eTFB eBFT meet nest in
/-- `yyz ~ xzy` gives `yyx ~ zxy`, carried by `yyy` -/
theorem FFT_BTF_of_FFB_TBF (h : K (tri F F B) (tri T B F)) : K (tri F F T) (tri B T F) :=
  (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest
    pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) (Base6.symm meet
    nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) h)

include carry pullF pullB eTBF eFBT meet nest in
/-- `yyz ~ xzy` gives `xxz ~ yzx`, carried by `zzz` -/
theorem TTB_FBT_of_FFB_TBF (h : K (tri F F B) (tri T B F)) : K (tri T T B) (tri F B T) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF)
    (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eFBT) (Base6.refl meet nest pullF
    (tri B B (tri B B B))) (Base6.symm meet nest pullF eTBF) h)

include carry pullF pullB eBTF eFTB meet nest in
/-- `yyz ~ xzy` gives `zzy ~ xyz`, carried by `xxx` -/
theorem BBF_TFB_of_FFB_TBF (h : K (tri F F B) (tri T B F)) : K (tri B B F) (tri T F B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF)
    (Base6.symm meet nest pullF eFTB) (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm meet nest pullF
    eFTB) (Base6.symm meet nest pullF eBTF) h)

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `yyz ~ xzy` gives `xxy ~ zyx`, carried by `yyy` and `zzz` -/
theorem TTF_BFT_of_FFB_TBF (h : K (tri F F B) (tri T B F)) : K (tri T T F) (tri B F T) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF)
    (Base6.symm meet nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF
    eFBT) (Base6.symm meet nest pullF eTBF) (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri
    F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.symm
    meet nest pullF eBFT) (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) h))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `yyz ~ xzy` gives `zzx ~ yxz`, carried by `yyy` and `xxx` -/
theorem BBT_FTB_of_FFB_TBF (h : K (tri F F B) (tri T B F)) : K (tri B B T) (tri F T B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF)
    (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm meet nest pullF eFTB) (Base6.refl meet nest pullF
    (tri T T (tri T T T))) (Base6.symm meet nest pullF eBTF) (cube_carries carry pullF pullB meet nest (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest
    pullF eTFB) (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F
    F (tri F F F))) h))

include carry pullF pullB eTFB eBFT meet nest in
/-- `zyy ~ yzx` gives `xyy ~ yxz`, carried by `yyy` -/
theorem TFF_FTB_of_BFF_FBT (h : K (tri B F F) (tri F B T)) : K (tri T F F) (tri F T B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F
    (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F
    F))) (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) h)

include carry pullF pullB eTBF eFBT meet nest in
/-- `zyy ~ yzx` gives `zxx ~ xzy`, carried by `zzz` -/
theorem BTT_TBF_of_BFF_FBT (h : K (tri B F F) (tri F B T)) : K (tri B T T) (tri T B F) :=
  (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest
    pullF eTBF) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF) (Base6.refl meet nest pullF (tri B
    B (tri B B B))) (Base6.symm meet nest pullF eFBT) h)

include carry pullF pullB eBTF eFTB meet nest in
/-- `zyy ~ yzx` gives `yzz ~ zyx`, carried by `xxx` -/
theorem FBB_BFT_of_BFF_FBT (h : K (tri B F F) (tri F B T)) : K (tri F B B) (tri B F T) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eBTF)
    (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eFTB) (Base6.refl
    meet nest pullF (tri T T (tri T T T))) h)

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `zyy ~ yzx` gives `yxx ~ xyz`, carried by `yyy` and `zzz` -/
theorem FTT_TFB_of_BFF_FBT (h : K (tri B F F) (tri F B T)) : K (tri F T T) (tri T F B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eTBF)
    (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eFBT) (Base6.refl
    meet nest pullF (tri B B (tri B B B))) (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB)
    (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) h))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `zyy ~ yzx` gives `xzz ~ zxy`, carried by `yyy` and `xxx` -/
theorem TBB_BTF_of_BFF_FBT (h : K (tri B F F) (tri F B T)) : K (tri T B B) (tri B T F) :=
  (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm meet nest
    pullF eBTF) (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest pullF (tri T
    T (tri T T T))) (Base6.symm meet nest pullF eFTB) (cube_carries carry pullF pullB meet nest (Base6.symm meet nest
    pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F)))
    (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF
    eBFT) h))

include carry pullF pullB eTFB eBFT meet nest in
/-- `yyz ~ zxx` gives `yyx ~ xzz`, carried by `yyy` -/
theorem FFT_TBB_of_FFB_BTT (h : K (tri F F B) (tri B T T)) : K (tri F F T) (tri T B B) :=
  (cube_carries carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest
    pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eTFB) (Base6.symm meet
    nest pullF eBFT) (Base6.symm meet nest pullF eBFT) h)

include carry pullF pullB eFBT meet nest in
/-- `yyz ~ zxx` gives that the squares of `x` and `z` pass each other: the cube of `z` makes the square of `x` that of
`y`, `z.zzz.xx ~ z.yy.zzz`, so `zz.zz.xx ~ z.yyz.zz ~ zz.xx.zz` -/
theorem squares_pass_of_FFB_BTT (h : K (tri F F B) (tri B T T)) (w : Word) :
    K (tri T T (tri B B w)) (tri B B (tri T T w)) :=
  (Base6.symm meet nest pullF (pullF B B _ _ (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B
    B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B T T w))) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B T T) w)) (Base6.trans meet nest
    pullF (carry _ _ B w (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT T))) (Base6.trans
    meet nest pullF (Base6.n23 carry pullF pullB meet nest B F B (tri B B T) w) (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest B F (Base6.n23 carry pullF pullB meet nest B B B T w)) (Base6.trans meet
    nest pullF (MetaClose.k3 carry pullF pullB meet nest B F (Base6.symm meet nest pullF (Base6.exch_of carry pullF
    pullB meet nest eFBT w))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
    meet nest B F F B (tri B B w))) (Base6.trans meet nest pullF (carry _ _ B (tri B B w) h) (Base6.n23 carry pullF
    pullB meet nest B B T T (tri B B w))))))))))))

include carry pullF pullB eFBT meet nest in
/-- `yyz ~ zxx` gives `xxz ~ zyy`: the squares of `x` and `z` pass each other, so `xx.zz.zzz ~ z.yyz.zzz` -/
theorem TTB_BFF_of_FFB_BTT (h : K (tri F F B) (tri B T T)) : K (tri T T B) (tri B F F) :=
  (pullB B (tri B B B) _ _ (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T B B (tri B B
    B)) (Base6.trans meet nest pullF (squares_pass_of_FFB_BTT carry pullF pullB eFBT meet nest h (tri B B B))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B T T (tri B B
    B))) (Base6.trans meet nest pullF (carry _ _ B (tri B B B) (Base6.symm meet nest pullF h)) (Base6.symm meet nest
    pullF (nest B F F B (tri B B B))))))))

include carry pullF pullB eBTF eFTB meet nest in
/-- `yyz ~ zxx` gives `zzy ~ yxx`, carried by `xxx` -/
theorem BBF_FTT_of_FFB_BTT (h : K (tri F F B) (tri B T T)) : K (tri B B F) (tri F T T) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF)
    (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eFTB) (Base6.refl meet nest pullF (tri T T (tri T T
    T))) (Base6.refl meet nest pullF (tri T T (tri T T T))) h)

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `yyz ~ zxx` gives `xxy ~ yzz`, carried by `yyy` and `zzz` -/
theorem TTF_FBB_of_FFB_BTT (h : K (tri F F B) (tri B T T)) : K (tri T T F) (tri F B B) :=
  (cube_carries carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF)
    (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B
    B))) (Base6.refl meet nest pullF (tri B B (tri B B B))) (cube_carries carry pullF pullB meet nest (Base6.refl meet
    nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF
    eTFB) (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eBFT) h))

include carry pullF pullB eFTB eTFB eBFT meet nest in
/-- `yyz ~ zxx` gives `zzx ~ xyy`: carried by `yyy`, then the theorem before it at the letters renamed -/
theorem BBT_TFF_of_FFB_BTT (h : K (tri F F B) (tri B T T)) : K (tri B B T) (tri T F F) :=
  (TTB_BFF_of_FFB_BTT (F := F) (B := T) (T := B) carry pullF pullB eFTB meet nest (cube_carries carry pullF pullB meet
    nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F)))
    (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) (Base6.symm
    meet nest pullF eBFT) h))

include pullF meet nest in
/-- `yzy ~ zyz` gives `zyz ~ yzy`, its two words exchanged -/
theorem BFB_FBF_of_FBF_BFB (h : K (tri F B F) (tri B F B)) : K (tri B F B) (tri F B F) :=
  (Base6.symm meet nest pullF h)

include carry pullF pullB eTBF meet nest in
/-- the squares give the cube, `yyy ~ zzy ~ zxz` -/
theorem cube_of_squares (h : K (tri F F t) (tri B B t)) : K (tri F F F) (tri B T B) :=
  (Base6.trans meet nest pullF (ClosingPairs.FFF_BBF_of_squares carry pullF pullB meet nest h)
    (ClosingPairs.BBF_BTB_of_squares carry pullF pullB eTBF meet nest h))

include carry pullF pullB eTBF eFBT meet nest in
/-- the squares give the word turned, `yzx ~ zzz ~ xzy` -/
theorem turned_of_squares (h : K (tri F F t) (tri B B t)) : K (tri F B T) (tri T B F) :=
  (Base6.trans meet nest pullF (ClosingPairs.FBT_BBB_of_squares carry pullF pullB eFBT meet nest h)
    (ClosingPairs.BBB_TBF_of_squares carry pullF pullB eTBF meet nest h))

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- the cube gives the braid, `yzy ~ xxx ~ zyz` -/
theorem braid_of_cube (h : K (tri F F F) (tri B T B)) : K (tri F B F) (tri B F B) :=
  (Base6.trans meet nest pullF (ClosingPairs.FBF_TTT_of_cube carry pullF pullB eTFB eBFT eTBF eFBT meet nest h)
    (Base6.symm meet nest pullF (ClosingPairs.BFB_TTT_of_cube carry pullF pullB eTBF eFBT meet nest h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the braid gives that the squares of `y` and `z` pass each other: `yyz ~ zxx` and `xxz ~ zyy`, so `yyz.z ~ z.xxz ~
zz.yy` -/
theorem squares_pass_of_braid (h : K (tri F B F) (tri B F B)) (w : Word) :
    K (tri F F (tri B B w)) (tri B B (tri F F w)) :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F B B w))
    (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B w (ClosingPairs.FFB_BTT_of_braid carry
    pullF pullB eTFB eBFT eTBF eFBT meet nest h)) (Base6.trans meet nest pullF (nest B T T B w) (Base6.trans meet nest
    pullF (carry _ _ B w (Base6.symm meet nest pullF (ClosingPairs.BFF_TTB_of_braid carry pullF pullB eBTF eFTB eTBF
    eFBT meet nest h))) (Base6.n23 carry pullF pullB meet nest B B F F w)))))

include carry pullF pullB eTFB meet nest in
/-- the squares of `y` and `x`, tied in front of one word, give those of `y` and `z` in front of every word: the cube
of `y`, read back, carries `x` to `z` -/
theorem squares_FB_of_squares_FT (h : K (tri F F t) (tri T T t)) (w : Word) : K (tri F F w) (tri B B w) :=
  (Spine.Six.tail2 carry pullF pullB meet nest (cube_carries_back carry pullF pullB meet nest (Base6.refl meet nest
    pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F
    F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF
    (tri F F (tri F F F))) (Spine.Six.tail2 carry pullF pullB meet nest h F)) w)

include carry pullF pullB eTBF meet nest in
/-- the squares of `z` and `x`, tied in front of one word, give those of `y` and `z` in front of every word: the cube
of `z`, read back, carries `x` to `y` -/
theorem squares_FB_of_squares_BT (h : K (tri B B t) (tri T T t)) (w : Word) : K (tri F F w) (tri B B w) :=
  (Spine.Six.tail2 carry pullF pullB meet nest (Base6.symm meet nest pullF (cube_carries_back carry pullF pullB meet
    nest (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.refl meet nest pullF (tri B B (tri B B B)))
    (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF
    eTBF) (Base6.refl meet nest pullF (tri B B (tri B B B))) (Spine.Six.tail2 carry pullF pullB meet nest h B))) w)

include carry pullF pullB eBFT meet nest in
/-- the squares of `y` and `z`, tied in front of one word, give `yz.w ~ xy.w` in front of every word: `zzy ~ zyx`, so
`zyy ~ yxy`, and `yyz ~ zyy ~ yxy` -/
theorem FB_TF_of_squares (h : K (tri F F t) (tri B B t)) (w : Word) : K (tri F B w) (tri T F w) :=
  (Spine.Six.flip2BF carry pullF pullB meet nest (Base6.trans meet nest pullF (ClosingPairs.FFB_BFF_of_squares carry
    pullF pullB meet nest h) (Spine.Six.flip2BF carry pullF pullB meet nest (Base6.symm meet nest pullF
    (ClosingPairs.BFT_BBF_of_squares carry pullF pullB eBFT meet nest h)) F)) w)

include carry pullF pullB eBTF eFTB eBFT meet nest in
/-- `yyz ~ zyy` gives the squares of `y` and `z` tied in front of every word: `ClosingPairs.squares_of_FFB_BFF`, over
other exchanges -/
theorem squares_of_FFB_BFF (h : K (tri F F B) (tri B F F)) (w : Word) : K (tri F F w) (tri B B w) :=
  (ClosingPairs.squares_of_FFB_BFF carry pullF pullB eBFT (RG.Any3.of_BFT_BTF_FTB_TBF carry pullF pullB meet nest eBFT
    eBTF eFTB) meet nest h w)

include carry pullF pullB eTBF meet nest in
/-- the squares of `y` and `z`, tied in front of one word, give `yyz ~ xxz`: `yy.z ~ zz.z ~ xx.z` -/
theorem FFB_TTB_of_squares (h : K (tri F F t) (tri B B t)) : K (tri F F B) (tri T T B) :=
  (Base6.trans meet nest pullF (Spine.Six.tail2 carry pullF pullB meet nest h B) (ClosingPairs.squares_third (F := B)
    (B := F) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF h) B))

include carry pullF pullB eTBF meet nest in
/-- the squares of `y` and `z`, tied in front of one word, give `yzy ~ yxz`: `zzy ~ zxz`, so `zy.w ~ xz.w` -/
theorem FBF_FTB_of_squares (h : K (tri F F t) (tri B B t)) : K (tri F B F) (tri F T B) :=
  (Spine.Six.flip2FB carry pullF pullB meet nest (Spine.Six.flip2BF carry pullF pullB meet nest
    (ClosingPairs.BBF_BTB_of_squares carry pullF pullB eTBF meet nest h) F) F)

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `yyz ~ yzx` gives the squares of `y` and `z` tied in front of every word: `ClosingPairs.squares_of_FFB_FBT`, over
other exchanges -/
theorem squares_of_FFB_FBT (h : K (tri F F B) (tri F B T)) (w : Word) : K (tri F F w) (tri B B w) :=
  (ClosingPairs.squares_of_FFB_FBT carry pullF pullB eBTF (RG.Any3.of_BTF_FTB_TBF_TFB carry pullF pullB meet nest eBTF
    eFTB eTBF) (RG.Any3.of_FTB_TBF_TFB_BFT carry pullF pullB meet nest eFTB eTBF (RG.Any3.of_BTF_FTB_TBF_TFB carry
    pullF pullB meet nest eBTF eFTB eTBF)) meet nest h w)

include carry pullF pullB eBTF eFTB eBFT meet nest in
/-- `yyz ~ yxy` gives the squares of `y` and `z` tied in front of every word: `ClosingPairs.squares_of_FFB_FTF`, over
other exchanges -/
theorem squares_of_FFB_FTF (h : K (tri F F B) (tri F T F)) (w : Word) : K (tri F F w) (tri B B w) :=
  (ClosingPairs.squares_of_FFB_FTF carry pullF pullB eBTF (RG.Any3.of_BFT_BTF_FTB_FBT carry pullF pullB meet nest eBFT
    eBTF eFTB) meet nest h w)

include carry pullF pullB eBFT eFBT meet nest in
/-- the squares of `y` and `z`, tied in front of one word, give `yyz ~ xyx`: `yyz ~ yz.x ~ xy.x` -/
theorem FFB_TFT_of_squares (h : K (tri F F t) (tri B B t)) : K (tri F F B) (tri T F T) :=
  (Base6.trans meet nest pullF (ClosingPairs.FFB_FBT_of_squares carry pullF pullB eFBT meet nest h) (FB_TF_of_squares
    carry pullF pullB eBFT meet nest h T))

include carry pullF pullB eFBT meet nest in
/-- the squares of `y` and `z`, tied in front of one word, give `zyy ~ zxx`: `zyy ~ zzz`, which `zzz` carries to `zxx
~ zzz` -/
theorem BFF_BTT_of_squares (h : K (tri F F t) (tri B B t)) : K (tri B F F) (tri B T T) :=
  (Base6.trans meet nest pullF (ClosingPairs.BFF_BBB_of_squares carry pullF pullB meet nest h) (Base6.symm meet nest
    pullF (cube_carries_back carry pullF pullB meet nest (Base6.refl meet nest pullF (tri B B (tri B B B)))
    (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B
    B))) (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.refl meet nest pullF (tri B B (tri B B B)))
    (ClosingPairs.BFF_BBB_of_squares carry pullF pullB meet nest h))))

include carry pullF pullB eTFB meet nest in
/-- the squares of `y` and `z`, tied in front of one word, give `zyy ~ yxy`: `zyy ~ yyz ~ yxy` -/
theorem BFF_FTF_of_squares (h : K (tri F F t) (tri B B t)) : K (tri B F F) (tri F T F) :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (ClosingPairs.FFB_BFF_of_squares carry pullF pullB meet
    nest h)) (ClosingPairs.FFB_FTF_of_squares carry pullF pullB eTFB meet nest h))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `zyy ~ xyx` gives the squares of `y` and `z` tied in front of every word: `ClosingPairs.squares_of_BFF_TFT`, over
other exchanges -/
theorem squares_of_BFF_TFT (h : K (tri B F F) (tri T F T)) (w : Word) : K (tri F F w) (tri B B w) :=
  (ClosingPairs.squares_of_BFF_TFT carry pullF pullB eBTF eFTB eTFB eBFT (RG.Any3.of_BFT_BTF_FTB_TBF carry pullF pullB
    meet nest eBFT eBTF eFTB) (RG.Any3.of_BFT_BTF_FTB_FBT carry pullF pullB meet nest eBFT eBTF eFTB) meet nest h w)

include carry pullF pullB eBFT eFBT meet nest in
/-- the squares of `y` and `z`, tied in front of one word, give `zyy ~ xyx`: `zyy ~ yyz ~ xyx` -/
theorem BFF_TFT_of_squares (h : K (tri F F t) (tri B B t)) : K (tri B F F) (tri T F T) :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (ClosingPairs.FFB_BFF_of_squares carry pullF pullB meet
    nest h)) (FFB_TFT_of_squares carry pullF pullB eBFT eFBT meet nest h))

include carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the cube, `yyy ~ zxz`, gives `yyz ~ xzy`: `ClosingPairs.FFB_TBF_of_cube`, over other exchanges -/
theorem FFB_TBF_of_cube (h : K (tri F F F) (tri B T B)) : K (tri F F B) (tri T B F) :=
  (ClosingPairs.FFB_TBF_of_cube carry pullF pullB (RG.Any3.of_FBT_TBF_TFB_BTF carry pullF pullB meet nest eFBT eTBF
    eTFB) eFTB eBFT eTBF eFBT meet nest h)

include carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest in
/-- the cube, `yyy ~ zxz`, gives `yzx ~ zyy`: `ClosingPairs.FBT_BFF_of_cube`, over other exchanges -/
theorem FBT_BFF_of_cube (h : K (tri F F F) (tri B T B)) : K (tri F B T) (tri B F F) :=
  (ClosingPairs.FBT_BFF_of_cube carry pullF pullB eBTF (RG.Any3.of_BFT_BTF_TBF_FTB carry pullF pullB meet nest eBFT
    eBTF eTBF) eTFB eBFT eTBF eFBT meet nest h)

include carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yyz ~ zxx` gives the braid, `yzy ~ zyz`: `ClosingPairs.braid_of_FFB_BTT`, over other exchanges -/
theorem braid_of_FFB_BTT (h : K (tri F F B) (tri B T T)) : K (tri F B F) (tri B F B) :=
  (ClosingPairs.braid_of_FFB_BTT carry pullF pullB (RG.Any3.of_FBT_TBF_TFB_BTF carry pullF pullB meet nest eFBT eTBF
    eTFB) eFTB eTFB eBFT eTBF meet nest h)

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- the braid, `yzy ~ zyz`, gives `yyz ~ zxx`: `ClosingPairs.FFB_BTT_of_braid`, over other exchanges -/
theorem FFB_BTT_of_braid (h : K (tri F B F) (tri B F B)) : K (tri F F B) (tri B T T) :=
  (ClosingPairs.FFB_BTT_of_braid carry pullF pullB eTFB eBFT (RG.Any3.of_BFT_BTF_FTB_TBF carry pullF pullB meet nest
    eBFT eBTF eFTB) (RG.Any3.of_BFT_BTF_FTB_FBT carry pullF pullB meet nest eBFT eBTF eFTB) meet nest h)

include carry pullF pullB eBFT meet nest in
/-- the braid, `yzy ~ zyz`, gives `yxy ~ xyx`, carried by `yyy` -/
theorem FTF_TFT_of_braid (h : K (tri F B F) (tri B F B)) : K (tri F T F) (tri T F T) :=
  (cube_carries_back carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet
    nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) h)

include carry pullF pullB eFBT meet nest in
/-- the braid, `yzy ~ zyz`, gives `xzx ~ zxz`, carried by `zzz` -/
theorem TBT_BTB_of_braid (h : K (tri F B F) (tri B F B)) : K (tri T B T) (tri B T B) :=
  (cube_carries_back carry pullF pullB meet nest (Base6.symm meet nest pullF eFBT) (Base6.refl meet nest pullF (tri B
    B (tri B B B))) (Base6.symm meet nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm
    meet nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B B))) h)

include carry pullF pullB eFTB eBFT meet nest in
/-- the braid, `yzy ~ zyz`, gives `zxz ~ xzx`, carried by `yyy` and `xxx` -/
theorem BTB_TBT_of_braid (h : K (tri F B F) (tri B F B)) : K (tri B T B) (tri T B T) :=
  (cube_carries_back carry pullF pullB meet nest (Base6.symm meet nest pullF eFTB) (Base6.refl meet nest pullF (tri T
    T (tri T T T))) (Base6.symm meet nest pullF eFTB) (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm
    meet nest pullF eFTB) (Base6.refl meet nest pullF (tri T T (tri T T T))) (cube_carries_back carry pullF pullB meet
    nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest
    pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri F F F)))
    (Base6.symm meet nest pullF eBFT) h))

end Lines
end ClosingSteps
end Tristar3
