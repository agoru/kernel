module

prelude
public import Base6
public import SpineSix
public import MetaClose

/-! The pairs of length three that the heap identifies. Of the pairs of words of three letters, 108 are tied in the
heap and apart in the group of the prelude. Each of them is equivalent, by derivations over the eleven lines, to one
of four ties: `yy.w ~ zz.w` (the squares), `yyy ~ zxz` (the cube), `yzy ~ zyz` (the braid) and `yzx ~ xzy` (the word
turned). For the pair `u ~ v` the theorem `<tie>_of_u_v` takes the tie of the two words and gives that tie, and
`u_v_of_<tie>` takes it back. The squares are taken in front of one word and given in front of every word.

Twenty pairs, one of each class under a renaming of the letters and an exchange of the two words, have a derivation
written out: a chain of clauses, nestings and the premise, in a context that the cancellations take off. The premise is
read at renamed letters too, since the cube of a letter carries a tie of two words to the tie of the two words with the
other two letters exchanged (`Spine.Six.catalyst`). Every other pair is one of these theorems at the letters renamed.
The words are in the letters `T`, `F`, `B`, the `x`, `y`, `z` of the comments. -/

@[expose] public section

namespace Tristar3
namespace ClosingPairs

section Lines
variable {Word : Type} {tri : Word → Word → Word → Word} {F B T v : Word} {K : Word → Word → Prop}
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

include carry pullF pullB eTFB meet nest in
/-- the squares of `y` and `z` tied in front of one word tie those of `y` and `x`: the cube of `y` carries `z` to `x` -/
theorem squares_third (h : K (tri F F v) (tri B B v)) (w : Word) :
    K (tri F F w) (tri T T w) :=
  (Spine.Six.tail2 carry pullF pullB meet nest (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri
    carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F
    F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) F) (Spine.Six.conj_tri carry pullF pullB meet
    nest (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri
    F F F))) F) (Spine.Six.tail2 carry pullF pullB meet nest h F)) w)

include carry pullF pullB meet nest in
/-- `yyy ~ yzz` gives `yy.w ~ zz.w` -/
theorem squares_of_FFF_FBB (h : K (tri F F F) (tri F B B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Spine.Six.tail2 carry pullF pullB meet nest (Spine.Six.flip2BF carry pullF pullB meet nest h B) w)

include carry pullF pullB meet nest in
/-- `yy.w ~ zz.w` gives `yyy ~ yzz` -/
theorem FFF_FBB_of_squares (h : K (tri F F v) (tri B B v))  :
    K (tri F F F) (tri F B B) :=
  (pullB B B _ _ (Base6.trans meet nest pullF (nest F F F B B) (Base6.trans meet nest pullF (carry _ _ F B
    (Spine.Six.tail2 carry pullF pullB meet nest h B)) (Base6.symm meet nest pullF (nest F B B B B)))))

include carry pullF pullB eBFT meet nest in
/-- `yyy ~ yxx` gives `yy.w ~ zz.w`: `squares_of_FFF_FBB` at the letters renamed -/
theorem squares_of_FFF_FTT (h : K (tri F F F) (tri F T T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (squares_of_FFF_FBB (F := F) (B := T)
    carry pullF pullB meet nest h F) w)

include carry pullF pullB eTFB meet nest in
/-- `yy.w ~ zz.w` gives `yyy ~ yxx`: `FFF_FBB_of_squares` at the letters renamed -/
theorem FFF_FTT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F F F) (tri F T T) :=
  (FFF_FBB_of_squares (F := F) (B := T) carry pullF pullB meet nest (squares_third carry pullF pullB eTFB meet nest h
    F))

include carry pullF pullB meet nest in
/-- `zyy ~ zzz` gives `yy.w ~ zz.w`: `squares_of_FFF_FBB` at the letters renamed -/
theorem squares_of_BFF_BBB (h : K (tri B F F) (tri B B B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_of_FFF_FBB (F := B) (B := F) carry pullF pullB meet nest (Base6.symm meet nest
    pullF h) w))

include carry pullF pullB meet nest in
/-- `yy.w ~ zz.w` gives `zyy ~ zzz`: `FFF_FBB_of_squares` at the letters renamed -/
theorem BFF_BBB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B F F) (tri B B B) :=
  (Base6.symm meet nest pullF (FFF_FBB_of_squares (F := B) (B := F) carry pullF pullB meet nest (Base6.symm meet nest
    pullF h)))

include carry pullF pullB eFBT meet nest in
/-- `zzz ~ zxx` gives `yy.w ~ zz.w`: `squares_of_FFF_FBB` at the letters renamed -/
theorem squares_of_BBB_BTT (h : K (tri B B B) (tri B T T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (squares_of_FFF_FBB (F := B) (B := T) carry pullF pullB meet nest h F) w))

include carry pullF pullB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `zzz ~ zxx`: `FFF_FBB_of_squares` at the letters renamed -/
theorem BBB_BTT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B B B) (tri B T T) :=
  (FFF_FBB_of_squares (F := B) (B := T) carry pullF pullB meet nest (squares_third (F := B) (B := F) (T := T) carry
    pullF pullB eTBF meet nest (Base6.symm meet nest pullF h) F))

include carry pullF pullB eBFT meet nest in
/-- `xyy ~ xxx` gives `yy.w ~ zz.w`: `squares_of_FFF_FBB` at the letters renamed -/
theorem squares_of_TFF_TTT (h : K (tri T F F) (tri T T T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    (squares_of_FFF_FBB (F := T) (B := F) carry pullF pullB meet nest (Base6.symm meet nest pullF h) F)) w)

include carry pullF pullB eTFB meet nest in
/-- `yy.w ~ zz.w` gives `xyy ~ xxx`: `FFF_FBB_of_squares` at the letters renamed -/
theorem TFF_TTT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri T F F) (tri T T T) :=
  (Base6.symm meet nest pullF (FFF_FBB_of_squares (F := T) (B := F) carry pullF pullB meet nest (Base6.symm meet nest
    pullF (squares_third carry pullF pullB eTFB meet nest h F))))

include carry pullF pullB eFBT meet nest in
/-- `xzz ~ xxx` gives `yy.w ~ zz.w`: `squares_of_FFF_FBB` at the letters renamed -/
theorem squares_of_TBB_TTT (h : K (tri T B B) (tri T T T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest (Base6.symm
    meet nest pullF (squares_of_FFF_FBB (F := T) (B := B) carry pullF pullB meet nest (Base6.symm meet nest pullF h)
    F)) w))

include carry pullF pullB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `xzz ~ xxx`: `FFF_FBB_of_squares` at the letters renamed -/
theorem TBB_TTT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri T B B) (tri T T T) :=
  (Base6.symm meet nest pullF (FFF_FBB_of_squares (F := T) (B := B) carry pullF pullB meet nest (Base6.symm meet nest
    pullF (squares_third (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF h)
    F))))

include carry pullF pullB eBFT meet nest in
/-- `yyy ~ zyx` gives `yy.w ~ zz.w` -/
theorem squares_of_FFF_BFT (h : K (tri F F F) (tri B F T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Spine.Six.tail2 carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
    meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT B)) (Base6.symm meet nest pullF (Base6.n23 carry
    pullF pullB meet nest B F F F B))) (Base6.trans meet nest pullF (carry _ _ B B h) (Base6.n23 carry pullF pullB
    meet nest B B F T B))) w)

include carry pullF pullB eBFT meet nest in
/-- `yy.w ~ zz.w` gives `yyy ~ zyx` -/
theorem FFF_BFT_of_squares (h : K (tri F F v) (tri B B v))  :
    K (tri F F F) (tri B F T) :=
  (Spine.Six.midpull carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23
    carry pullF pullB meet nest B F F F B) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest
    eBFT B) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T B)))) (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF (nest F F F T B)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB
    meet nest T B (Spine.Six.tail2 carry pullF pullB meet nest h F)) (nest B B F T B)))))

include carry pullF pullB eTFB eBFT meet nest in
/-- `yyy ~ xyz` gives `yy.w ~ zz.w`: `squares_of_FFF_BFT` at the letters renamed -/
theorem squares_of_FFF_TFB (h : K (tri F F F) (tri T F B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (squares_of_FFF_BFT (F := F) (B := T) (T
    := B) carry pullF pullB eTFB meet nest h F) w)

include carry pullF pullB eTFB meet nest in
/-- `yy.w ~ zz.w` gives `yyy ~ xyz`: `FFF_BFT_of_squares` at the letters renamed -/
theorem FFF_TFB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F F F) (tri T F B) :=
  (FFF_BFT_of_squares (F := F) (B := T) (T := B) carry pullF pullB eTFB meet nest (squares_third carry pullF pullB
    eTFB meet nest h F))

include carry pullF pullB eFBT meet nest in
/-- `yzx ~ zzz` gives `yy.w ~ zz.w`: `squares_of_FFF_BFT` at the letters renamed -/
theorem squares_of_FBT_BBB (h : K (tri F B T) (tri B B B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_of_FFF_BFT (F := B) (B := F) (T := T) carry pullF pullB eFBT meet nest
    (Base6.symm meet nest pullF h) w))

include carry pullF pullB eFBT meet nest in
/-- `yy.w ~ zz.w` gives `yzx ~ zzz`: `FFF_BFT_of_squares` at the letters renamed -/
theorem FBT_BBB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F B T) (tri B B B) :=
  (Base6.symm meet nest pullF (FFF_BFT_of_squares (F := B) (B := F) (T := T) carry pullF pullB eFBT meet nest
    (Base6.symm meet nest pullF h)))

include carry pullF pullB eFTB eBFT meet nest in
/-- `yxz ~ xxx` gives `yy.w ~ zz.w`: `squares_of_FFF_BFT` at the letters renamed -/
theorem squares_of_FTB_TTT (h : K (tri F T B) (tri T T T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    (squares_of_FFF_BFT (F := T) (B := F) (T := B) carry pullF pullB eFTB meet nest (Base6.symm meet nest pullF h) F))
    w)

include carry pullF pullB eFTB eTFB meet nest in
/-- `yy.w ~ zz.w` gives `yxz ~ xxx`: `FFF_BFT_of_squares` at the letters renamed -/
theorem FTB_TTT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F T B) (tri T T T) :=
  (Base6.symm meet nest pullF (FFF_BFT_of_squares (F := T) (B := F) (T := B) carry pullF pullB eFTB meet nest
    (Base6.symm meet nest pullF (squares_third carry pullF pullB eTFB meet nest h F))))

include carry pullF pullB eTBF eFBT meet nest in
/-- `zzz ~ xzy` gives `yy.w ~ zz.w`: `squares_of_FFF_BFT` at the letters renamed -/
theorem squares_of_BBB_TBF (h : K (tri B B B) (tri T B F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (squares_of_FFF_BFT (F := B) (B := T) (T := F) carry pullF pullB eTBF meet nest h F) w))

include carry pullF pullB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `zzz ~ xzy`: `FFF_BFT_of_squares` at the letters renamed -/
theorem BBB_TBF_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B B B) (tri T B F) :=
  (FFF_BFT_of_squares (F := B) (B := T) (T := F) carry pullF pullB eTBF meet nest (squares_third (F := B) (B := F) (T
    := T) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF h) F))

include carry pullF pullB eBTF eFBT meet nest in
/-- `zxy ~ xxx` gives `yy.w ~ zz.w`: `squares_of_FFF_BFT` at the letters renamed -/
theorem squares_of_BTF_TTT (h : K (tri B T F) (tri T T T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest (Base6.symm
    meet nest pullF (squares_of_FFF_BFT (F := T) (B := B) (T := F) carry pullF pullB eBTF meet nest (Base6.symm meet
    nest pullF h) F)) w))

include carry pullF pullB eBTF eTBF meet nest in
/-- `yy.w ~ zz.w` gives `zxy ~ xxx`: `FFF_BFT_of_squares` at the letters renamed -/
theorem BTF_TTT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B T F) (tri T T T) :=
  (Base6.symm meet nest pullF (FFF_BFT_of_squares (F := T) (B := B) (T := F) carry pullF pullB eBTF meet nest
    (Base6.symm meet nest pullF (squares_third (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm
    meet nest pullF h) F))))

include carry pullF pullB meet nest in
/-- `yyy ~ zzy` gives `yy.w ~ zz.w` -/
theorem squares_of_FFF_BBF (h : K (tri F F F) (tri B B F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Spine.Six.tail2 carry pullF pullB meet nest (Spine.Six.tail2 carry pullF pullB meet nest h B) w)

include carry pullF pullB meet nest in
/-- `yy.w ~ zz.w` gives `yyy ~ zzy` -/
theorem FFF_BBF_of_squares (h : K (tri F F v) (tri B B v))  :
    K (tri F F F) (tri B B F) :=
  (Spine.Six.tail2 carry pullF pullB meet nest h F)

include carry pullF pullB eBFT meet nest in
/-- `yyy ~ xxy` gives `yy.w ~ zz.w`: `squares_of_FFF_BBF` at the letters renamed -/
theorem squares_of_FFF_TTF (h : K (tri F F F) (tri T T F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (squares_of_FFF_BBF (F := F) (B := T)
    carry pullF pullB meet nest h F) w)

include carry pullF pullB eTFB meet nest in
/-- `yy.w ~ zz.w` gives `yyy ~ xxy`: `FFF_BBF_of_squares` at the letters renamed -/
theorem FFF_TTF_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F F F) (tri T T F) :=
  (FFF_BBF_of_squares (F := F) (B := T) carry pullF pullB meet nest (squares_third carry pullF pullB eTFB meet nest h
    F))

include carry pullF pullB meet nest in
/-- `yyz ~ zzz` gives `yy.w ~ zz.w`: `squares_of_FFF_BBF` at the letters renamed -/
theorem squares_of_FFB_BBB (h : K (tri F F B) (tri B B B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_of_FFF_BBF (F := B) (B := F) carry pullF pullB meet nest (Base6.symm meet nest
    pullF h) w))

include carry pullF pullB meet nest in
/-- `yy.w ~ zz.w` gives `yyz ~ zzz`: `FFF_BBF_of_squares` at the letters renamed -/
theorem FFB_BBB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F F B) (tri B B B) :=
  (Base6.symm meet nest pullF (FFF_BBF_of_squares (F := B) (B := F) carry pullF pullB meet nest (Base6.symm meet nest
    pullF h)))

include carry pullF pullB eBFT meet nest in
/-- `yyx ~ xxx` gives `yy.w ~ zz.w`: `squares_of_FFF_BBF` at the letters renamed -/
theorem squares_of_FFT_TTT (h : K (tri F F T) (tri T T T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    (squares_of_FFF_BBF (F := T) (B := F) carry pullF pullB meet nest (Base6.symm meet nest pullF h) F)) w)

include carry pullF pullB eTFB meet nest in
/-- `yy.w ~ zz.w` gives `yyx ~ xxx`: `FFF_BBF_of_squares` at the letters renamed -/
theorem FFT_TTT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F F T) (tri T T T) :=
  (Base6.symm meet nest pullF (FFF_BBF_of_squares (F := T) (B := F) carry pullF pullB meet nest (Base6.symm meet nest
    pullF (squares_third carry pullF pullB eTFB meet nest h F))))

include carry pullF pullB eFBT meet nest in
/-- `zzz ~ xxz` gives `yy.w ~ zz.w`: `squares_of_FFF_BBF` at the letters renamed -/
theorem squares_of_BBB_TTB (h : K (tri B B B) (tri T T B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (squares_of_FFF_BBF (F := B) (B := T) carry pullF pullB meet nest h F) w))

include carry pullF pullB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `zzz ~ xxz`: `FFF_BBF_of_squares` at the letters renamed -/
theorem BBB_TTB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B B B) (tri T T B) :=
  (FFF_BBF_of_squares (F := B) (B := T) carry pullF pullB meet nest (squares_third (F := B) (B := F) (T := T) carry
    pullF pullB eTBF meet nest (Base6.symm meet nest pullF h) F))

include carry pullF pullB eFBT meet nest in
/-- `zzx ~ xxx` gives `yy.w ~ zz.w`: `squares_of_FFF_BBF` at the letters renamed -/
theorem squares_of_BBT_TTT (h : K (tri B B T) (tri T T T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest (Base6.symm
    meet nest pullF (squares_of_FFF_BBF (F := T) (B := B) carry pullF pullB meet nest (Base6.symm meet nest pullF h)
    F)) w))

include carry pullF pullB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `zzx ~ xxx`: `FFF_BBF_of_squares` at the letters renamed -/
theorem BBT_TTT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B B T) (tri T T T) :=
  (Base6.symm meet nest pullF (FFF_BBF_of_squares (F := T) (B := B) carry pullF pullB meet nest (Base6.symm meet nest
    pullF (squares_third (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF h)
    F))))

include carry pullF pullB eTFB eBFT meet nest in
/-- `yyy ~ xzx` gives `yyy ~ zxz`, the letters carried by cubes -/
theorem cube_of_FFF_TBT (h : K (tri F F F) (tri T B T)) :
    K (tri F F F) (tri B T B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet
    nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF
    (tri F F (tri F F F))) F) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eBFT)
    (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) F) h)

include carry pullF pullB eTFB eBFT meet nest in
/-- `yyy ~ zxz` gives `yyy ~ xzx`, the letters carried by cubes -/
theorem FFF_TBT_of_cube (h : K (tri F F F) (tri B T B)) :
    K (tri F F F) (tri T B T) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet
    nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF
    (tri F F (tri F F F))) F) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB)
    (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eTFB) F) h)

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `yzy ~ xxx` gives `yyy ~ zxz`, the letters carried by cubes -/
theorem cube_of_FBF_TTT (h : K (tri F B F) (tri T T T)) :
    K (tri F F F) (tri B T B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eFTB) (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eFTB) T) (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest pullF (tri T T (tri T T T)))
    (Base6.symm meet nest pullF eBTF) T) (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest
    pullF eBFT) F) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F)))
    (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) F) (Base6.symm meet nest
    pullF h)))

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `yyy ~ zxz` gives `yzy ~ xxx`, the letters carried by cubes -/
theorem FBF_TTT_of_cube (h : K (tri F F F) (tri B T B)) :
    K (tri F B F) (tri T T T) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eFBT) B)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF
    eTBF) (Base6.symm meet nest pullF eTBF) B) (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri
    carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) (Base6.symm meet
    nest pullF eTFB) F) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F
    F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) F)
    (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB meet nest in
/-- `yxy ~ zzz` gives `yyy ~ zxz`, the letters carried by cubes -/
theorem cube_of_FTF_BBB (h : K (tri F T F) (tri B B B)) :
    K (tri F F F) (tri B T B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eFTB) (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eFTB) T) (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest pullF (tri T T (tri T T T)))
    (Base6.symm meet nest pullF eBTF) T) (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB meet nest in
/-- `yyy ~ zxz` gives `yxy ~ zzz`, the letters carried by cubes -/
theorem FTF_BBB_of_cube (h : K (tri F F F) (tri B T B)) :
    K (tri F T F) (tri B B B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eFTB) (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm meet nest pullF eFTB) T)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF
    eBTF) (Base6.symm meet nest pullF eBTF) T) (Base6.symm meet nest pullF h))

include carry pullF pullB eTBF eFBT meet nest in
/-- `zyz ~ xxx` gives `yyy ~ zxz`, the letters carried by cubes -/
theorem cube_of_BFB_TTT (h : K (tri B F B) (tri T T T)) :
    K (tri F F F) (tri B T B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eFBT) (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eFBT) B) (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eTBF)
    (Base6.refl meet nest pullF (tri B B (tri B B B))) B) (Base6.symm meet nest pullF h))

include carry pullF pullB eTBF eFBT meet nest in
/-- `yyy ~ zxz` gives `zyz ~ xxx`, the letters carried by cubes -/
theorem BFB_TTT_of_cube (h : K (tri F F F) (tri B T B)) :
    K (tri B F B) (tri T T T) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet
    nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B
    B))) B) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest
    pullF eTBF) (Base6.symm meet nest pullF eTBF) B) (Base6.symm meet nest pullF h))

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `zzz ~ xyx` gives `yyy ~ zxz`, the letters carried by cubes -/
theorem cube_of_BBB_TFT (h : K (tri B B B) (tri T F T)) :
    K (tri F F F) (tri B T B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eFBT) (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eFBT) B) (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eTBF)
    (Base6.refl meet nest pullF (tri B B (tri B B B))) B) (Spine.Six.catalyst carry pullF pullB meet nest
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF
    eTFB) (Base6.symm meet nest pullF eTFB) F) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest
    pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) F) h))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `yyy ~ zxz` gives `zzz ~ xyx`, the letters carried by cubes -/
theorem BBB_TFT_of_cube (h : K (tri F F F) (tri B T B)) :
    K (tri B B B) (tri T F T) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eBTF) (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF) T) (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm meet nest pullF eFTB)
    (Base6.refl meet nest pullF (tri T T (tri T T T))) T) (Spine.Six.catalyst carry pullF pullB meet nest
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) F) (Spine.Six.conj_tri
    carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) (Base6.symm meet
    nest pullF eTFB) F) h))

include carry pullF pullB eBTF eTFB eBFT meet nest in
/-- `yyz ~ yzx` gives `yy.w ~ zz.w` -/
theorem squares_of_FFB_FBT (h : K (tri F F B) (tri F B T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (Spine.Six.flip2BF carry pullF pullB meet
    nest (pullB F B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T
    F F F B) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F F B) (Base6.exch_of carry pullF
    pullB meet nest eTFB B))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F
    (Spine.Six.flip2BF carry pullF pullB meet nest h B)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F F B T B)) (carry _ _ F B (Spine.Six.flip2BF carry pullF pullB meet nest h
    T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F B T T B))
    (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T B (Spine.Six.flip2BF carry pullF pullB
    meet nest h T)) (nest B T T T B))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry
    pullF pullB meet nest B T T T B) (Base6.exch_of carry pullF pullB meet nest eBTF B)) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F B)) (Base6.symm meet nest pullF (nest T
    T T F B))))))) w) w)

include carry pullF pullB eFBT meet nest in
/-- `yy.w ~ zz.w` gives `yyz ~ yzx` -/
theorem FFB_FBT_of_squares (h : K (tri F F v) (tri B B v))  :
    K (tri F F B) (tri F B T) :=
  (Spine.Six.midpull carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _
    F B (Spine.Six.tail2 carry pullF pullB meet nest h B)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB
    meet nest F B B B B) (Base6.exch_of carry pullF pullB meet nest eFBT B))) (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B T B))
    (Base6.symm meet nest pullF (nest B B B T B))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
    nest T B (Base6.symm meet nest pullF (Spine.Six.tail2 carry pullF pullB meet nest h B))) (nest F F B T B)))))

include carry pullF pullB eTFB eBFT eTBF meet nest in
/-- `yyx ~ yxz` gives `yy.w ~ zz.w`: `squares_of_FFB_FBT` at the letters renamed -/
theorem squares_of_FFT_FTB (h : K (tri F F T) (tri F T B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (squares_of_FFB_FBT (F := F) (B := T) (T
    := B) carry pullF pullB eTBF eBFT eTFB meet nest h F) w)

include carry pullF pullB eFTB eTFB meet nest in
/-- `yy.w ~ zz.w` gives `yyx ~ yxz`: `FFB_FBT_of_squares` at the letters renamed -/
theorem FFT_FTB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F F T) (tri F T B) :=
  (FFB_FBT_of_squares (F := F) (B := T) (T := B) carry pullF pullB eFTB meet nest (squares_third carry pullF pullB
    eTFB meet nest h F))

include carry pullF pullB eFTB eTBF eFBT meet nest in
/-- `zyx ~ zzy` gives `yy.w ~ zz.w`: `squares_of_FFB_FBT` at the letters renamed -/
theorem squares_of_BFT_BBF (h : K (tri B F T) (tri B B F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_of_FFB_FBT (F := B) (B := F) (T := T) carry pullF pullB eFTB eTBF eFBT meet
    nest (Base6.symm meet nest pullF h) w))

include carry pullF pullB eBFT meet nest in
/-- `yy.w ~ zz.w` gives `zyx ~ zzy`: `FFB_FBT_of_squares` at the letters renamed -/
theorem BFT_BBF_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B F T) (tri B B F) :=
  (Base6.symm meet nest pullF (FFB_FBT_of_squares (F := B) (B := F) (T := T) carry pullF pullB eBFT meet nest
    (Base6.symm meet nest pullF h)))

include carry pullF pullB eTFB eTBF eFBT meet nest in
/-- `zzx ~ zxy` gives `yy.w ~ zz.w`: `squares_of_FFB_FBT` at the letters renamed -/
theorem squares_of_BBT_BTF (h : K (tri B B T) (tri B T F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (squares_of_FFB_FBT (F := B) (B := T) (T := F) carry pullF pullB eTFB eFBT eTBF meet nest h F) w))

include carry pullF pullB eBTF eTBF meet nest in
/-- `yy.w ~ zz.w` gives `zzx ~ zxy`: `FFB_FBT_of_squares` at the letters renamed -/
theorem BBT_BTF_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B B T) (tri B T F) :=
  (FFB_FBT_of_squares (F := B) (B := T) (T := F) carry pullF pullB eBTF meet nest (squares_third (F := B) (B := F) (T
    := T) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF h) F))

include carry pullF pullB eBTF eFTB eBFT eFBT meet nest in
/-- `xyz ~ xxy` gives `yy.w ~ zz.w`: `squares_of_FFB_FBT` at the letters renamed -/
theorem squares_of_TFB_TTF (h : K (tri T F B) (tri T T F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    (squares_of_FFB_FBT (F := T) (B := F) (T := B) carry pullF pullB eFBT eBTF eFTB meet nest (Base6.symm meet nest
    pullF h) F)) w)

include carry pullF pullB eTFB meet nest in
/-- `yy.w ~ zz.w` gives `xyz ~ xxy`: `FFB_FBT_of_squares` at the letters renamed -/
theorem TFB_TTF_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri T F B) (tri T T F) :=
  (Base6.symm meet nest pullF (FFB_FBT_of_squares (F := T) (B := F) (T := B) carry pullF pullB eTFB meet nest
    (Base6.symm meet nest pullF (squares_third carry pullF pullB eTFB meet nest h F))))

include carry pullF pullB eBTF eFTB eBFT eFBT meet nest in
/-- `xzy ~ xxz` gives `yy.w ~ zz.w`: `squares_of_FFB_FBT` at the letters renamed -/
theorem squares_of_TBF_TTB (h : K (tri T B F) (tri T T B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest (Base6.symm
    meet nest pullF (squares_of_FFB_FBT (F := T) (B := B) (T := F) carry pullF pullB eBFT eFTB eBTF meet nest
    (Base6.symm meet nest pullF h) F)) w))

include carry pullF pullB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `xzy ~ xxz`: `FFB_FBT_of_squares` at the letters renamed -/
theorem TBF_TTB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri T B F) (tri T T B) :=
  (Base6.symm meet nest pullF (FFB_FBT_of_squares (F := T) (B := B) (T := F) carry pullF pullB eTBF meet nest
    (Base6.symm meet nest pullF (squares_third (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm
    meet nest pullF h) F))))

include carry pullF pullB eBTF eFBT meet nest in
/-- `yyz ~ yxy` gives `yy.w ~ zz.w` -/
theorem squares_of_FFB_FTF (h : K (tri F F B) (tri F T F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (Spine.Six.flip2BF carry pullF pullB meet nest (pullB T B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (nest B B B T B) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
    nest B B B T B) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT B)))) (Base6.trans
    meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B B B)) (Base6.trans meet
    nest pullF (Base6.symm meet nest pullF (nest F B B B B)) (MetaClose.k1 carry pullF pullB meet nest B B
    (Spine.Six.flip2BF carry pullF pullB meet nest h B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (nest T F B B B) (Base6.trans meet nest pullF (carry _ _ T B (Spine.Six.flip2BF carry pullF pullB meet nest h B))
    (Base6.n23 carry pullF pullB meet nest T T F B B))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest T T (Spine.Six.flip2BF carry pullF pullB meet nest h B)) (Base6.symm
    meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF B))) (Base6.trans meet nest pullF (Base6.symm meet
    nest pullF (Base6.n23 carry pullF pullB meet nest B T T T B)) (Base6.symm meet nest pullF (nest B T T T B)))))))
    w) w))

include carry pullF pullB eTFB meet nest in
/-- `yy.w ~ zz.w` gives `yyz ~ yxy` -/
theorem FFB_FTF_of_squares (h : K (tri F F v) (tri B B v))  :
    K (tri F F B) (tri F T F) :=
  (Spine.Six.midpull carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23
    carry pullF pullB meet nest F F F B B) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of
    carry pullF pullB meet nest eTFB B)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F F
    B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T B (squares_third carry pullF pullB
    eTFB meet nest h F)) (Base6.symm meet nest pullF (nest T T T F B))) (Base6.trans meet nest pullF (MetaClose.k1
    carry pullF pullB meet nest F B (Base6.symm meet nest pullF (squares_third carry pullF pullB eTFB meet nest h T)))
    (nest F F T F B)))))

include carry pullF pullB eFTB eBFT eTBF meet nest in
/-- `yyx ~ yzy` gives `yy.w ~ zz.w`: `squares_of_FFB_FTF` at the letters renamed -/
theorem squares_of_FFT_FBF (h : K (tri F F T) (tri F B F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (squares_of_FFB_FTF (F := F) (B := T) (T
    := B) carry pullF pullB eTBF eFTB meet nest h F) w)

include carry pullF pullB eTFB eBFT meet nest in
/-- `yy.w ~ zz.w` gives `yyx ~ yzy`: `FFB_FTF_of_squares` at the letters renamed -/
theorem FFT_FBF_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F F T) (tri F B F) :=
  (FFB_FTF_of_squares (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (squares_third carry pullF pullB
    eTFB meet nest h F))

include carry pullF pullB eBTF eTFB eFBT meet nest in
/-- `zyz ~ zzx` gives `yy.w ~ zz.w`: `squares_of_FFB_FTF` at the letters renamed -/
theorem squares_of_BFB_BBT (h : K (tri B F B) (tri B B T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (squares_of_FFB_FTF (F := B) (B := T) (T := F) carry pullF pullB eTFB eBTF meet nest (Base6.symm meet nest pullF
    h) F) w))

include carry pullF pullB eTBF eFBT meet nest in
/-- `yy.w ~ zz.w` gives `zyz ~ zzx`: `FFB_FTF_of_squares` at the letters renamed -/
theorem BFB_BBT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B F B) (tri B B T) :=
  (Base6.symm meet nest pullF (FFB_FTF_of_squares (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (squares_third (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF h) F)))

include carry pullF pullB eFTB eBFT meet nest in
/-- `zzy ~ zxz` gives `yy.w ~ zz.w`: `squares_of_FFB_FTF` at the letters renamed -/
theorem squares_of_BBF_BTB (h : K (tri B B F) (tri B T B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_of_FFB_FTF (F := B) (B := F) (T := T) carry pullF pullB eFTB eBFT meet nest h
    w))

include carry pullF pullB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `zzy ~ zxz`: `FFB_FTF_of_squares` at the letters renamed -/
theorem BBF_BTB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B B F) (tri B T B) :=
  (FFB_FTF_of_squares (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBFT eTBF eFBT meet nest in
/-- `xyx ~ xxz` gives `yy.w ~ zz.w`: `squares_of_FFB_FTF` at the letters renamed -/
theorem squares_of_TFT_TTB (h : K (tri T F T) (tri T T B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest (Base6.symm
    meet nest pullF (squares_of_FFB_FTF (F := T) (B := B) (T := F) carry pullF pullB eBFT eTBF meet nest (Base6.symm
    meet nest pullF h) F)) w))

include carry pullF pullB eFTB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `xyx ~ xxz`: `FFB_FTF_of_squares` at the letters renamed -/
theorem TFT_TTB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri T F T) (tri T T B) :=
  (Base6.symm meet nest pullF (FFB_FTF_of_squares (F := T) (B := B) (T := F) carry pullF pullB eFTB meet nest
    (Base6.symm meet nest pullF (squares_third (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm
    meet nest pullF h) F))))

include carry pullF pullB eTFB eBFT eFBT meet nest in
/-- `xzx ~ xxy` gives `yy.w ~ zz.w`: `squares_of_FFB_FTF` at the letters renamed -/
theorem squares_of_TBT_TTF (h : K (tri T B T) (tri T T F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    (squares_of_FFB_FTF (F := T) (B := F) (T := B) carry pullF pullB eFBT eTFB meet nest (Base6.symm meet nest pullF
    h) F)) w)

include carry pullF pullB eBTF eTFB meet nest in
/-- `yy.w ~ zz.w` gives `xzx ~ xxy`: `FFB_FTF_of_squares` at the letters renamed -/
theorem TBT_TTF_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri T B T) (tri T T F) :=
  (Base6.symm meet nest pullF (FFB_FTF_of_squares (F := T) (B := F) (T := B) carry pullF pullB eBTF meet nest
    (Base6.symm meet nest pullF (squares_third carry pullF pullB eTFB meet nest h F))))

include carry pullF pullB eBFT eTBF meet nest in
/-- `yyz ~ zyy` gives `yy.w ~ zz.w` -/
theorem squares_of_FFB_BFF (h : K (tri F F B) (tri B F F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (Spine.Six.tail2 carry pullF pullB meet
    nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest F F B B (tri B T B))) (Base6.trans meet nest pullF (Base6.symm meet
    nest pullF (nest F F B B (tri B T B))) (MetaClose.k1 carry pullF pullB meet nest B (tri B T B) h))) (Base6.trans
    meet nest pullF (nest B F F B (tri B T B)) (Base6.trans meet nest pullF (carry _ _ B (tri B T B) h) (Base6.symm
    meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri B F F) B T B))))) (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (carry _ _ B B (Base6.trans meet nest pullF (nest B F F B T) (carry _ _ B T h)))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B B (tri B F F) T B)) (MetaClose.k1 carry pullF
    pullB meet nest T B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF F)))))
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T B (tri B B F) T B) (carry _ _ T B (Base6.trans
    meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B F T) (Base6.symm meet nest pullF (Base6.exch_of carry
    pullF pullB meet nest eTBF T))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T B (tri B
    B T) B) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.n23 carry pullF pullB meet nest B B B T B)))))) w) w)

include carry pullF pullB meet nest in
/-- `yy.w ~ zz.w` gives `yyz ~ zyy` -/
theorem FFB_BFF_of_squares (h : K (tri F F v) (tri B B v))  :
    K (tri F F B) (tri B F F) :=
  (pullB B B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B
    B (Spine.Six.tail2 carry pullF pullB meet nest h B)) (nest B B B B B)) (Base6.trans meet nest pullF (carry _ _ B B
    (Base6.symm meet nest pullF (Spine.Six.tail2 carry pullF pullB meet nest h B))) (Base6.symm meet nest pullF (nest
    B F F B B)))))

include carry pullF pullB eBTF eTFB eBFT meet nest in
/-- `yyx ~ xyy` gives `yy.w ~ zz.w`: `squares_of_FFB_BFF` at the letters renamed -/
theorem squares_of_FFT_TFF (h : K (tri F F T) (tri T F F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (squares_of_FFB_BFF (F := F) (B := T) (T
    := B) carry pullF pullB eTFB eBTF meet nest h F) w)

include carry pullF pullB eTFB meet nest in
/-- `yy.w ~ zz.w` gives `yyx ~ xyy`: `FFB_BFF_of_squares` at the letters renamed -/
theorem FFT_TFF_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F F T) (tri T F F) :=
  (FFB_BFF_of_squares (F := F) (B := T) carry pullF pullB meet nest (squares_third carry pullF pullB eTFB meet nest h
    F))

include carry pullF pullB eTFB eFBT meet nest in
/-- `yzz ~ zzy` gives `yy.w ~ zz.w`: `squares_of_FFB_BFF` at the letters renamed -/
theorem squares_of_FBB_BBF (h : K (tri F B B) (tri B B F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_of_FFB_BFF (F := B) (B := F) (T := T) carry pullF pullB eFBT eTFB meet nest
    (Base6.symm meet nest pullF h) w))

include carry pullF pullB meet nest in
/-- `yy.w ~ zz.w` gives `yzz ~ zzy`: `FFB_BFF_of_squares` at the letters renamed -/
theorem FBB_BBF_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F B B) (tri B B F) :=
  (Base6.symm meet nest pullF (FFB_BFF_of_squares (F := B) (B := F) carry pullF pullB meet nest (Base6.symm meet nest
    pullF h)))

include carry pullF pullB eFTB eBFT meet nest in
/-- `yxx ~ xxy` gives `yy.w ~ zz.w`: `squares_of_FFB_BFF` at the letters renamed -/
theorem squares_of_FTT_TTF (h : K (tri F T T) (tri T T F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    (squares_of_FFB_BFF (F := T) (B := F) (T := B) carry pullF pullB eFTB eBFT meet nest (Base6.symm meet nest pullF
    h) F)) w)

include carry pullF pullB eTFB meet nest in
/-- `yy.w ~ zz.w` gives `yxx ~ xxy`: `FFB_BFF_of_squares` at the letters renamed -/
theorem FTT_TTF_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F T T) (tri T T F) :=
  (Base6.symm meet nest pullF (FFB_BFF_of_squares (F := T) (B := F) carry pullF pullB meet nest (Base6.symm meet nest
    pullF (squares_third carry pullF pullB eTFB meet nest h F))))

include carry pullF pullB eFTB eTBF eFBT meet nest in
/-- `zzx ~ xzz` gives `yy.w ~ zz.w`: `squares_of_FFB_BFF` at the letters renamed -/
theorem squares_of_BBT_TBB (h : K (tri B B T) (tri T B B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (squares_of_FFB_BFF (F := B) (B := T) (T := F) carry pullF pullB eTBF eFTB meet nest h F) w))

include carry pullF pullB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `zzx ~ xzz`: `FFB_BFF_of_squares` at the letters renamed -/
theorem BBT_TBB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B B T) (tri T B B) :=
  (FFB_BFF_of_squares (F := B) (B := T) carry pullF pullB meet nest (squares_third (F := B) (B := F) (T := T) carry
    pullF pullB eTBF meet nest (Base6.symm meet nest pullF h) F))

include carry pullF pullB eBTF eFBT meet nest in
/-- `zxx ~ xxz` gives `yy.w ~ zz.w`: `squares_of_FFB_BFF` at the letters renamed -/
theorem squares_of_BTT_TTB (h : K (tri B T T) (tri T T B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest (Base6.symm
    meet nest pullF (squares_of_FFB_BFF (F := T) (B := B) (T := F) carry pullF pullB eBTF eFBT meet nest (Base6.symm
    meet nest pullF h) F)) w))

include carry pullF pullB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `zxx ~ xxz`: `FFB_BFF_of_squares` at the letters renamed -/
theorem BTT_TTB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B T T) (tri T T B) :=
  (Base6.symm meet nest pullF (FFB_BFF_of_squares (F := T) (B := B) carry pullF pullB meet nest (Base6.symm meet nest
    pullF (squares_third (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF h)
    F))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF meet nest in
/-- `yyz ~ zxx` gives `yzy ~ zyz` -/
theorem braid_of_FFB_BTT (h : K (tri F F B) (tri B T T)) :
    K (tri F B F) (tri B F B) :=
  have h1 : K (tri F F T) (tri T B B) := (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri
    F F F))) (Base6.symm meet nest pullF eTFB) F) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eTFB) (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eBFT) F) h)
  have h2 : K (tri B B F) (tri F T T) := (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest
    pullF eFTB) T) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eFTB) (Base6.refl meet
    nest pullF (tri T T (tri T T T))) (Base6.refl meet nest pullF (tri T T (tri T T T))) T) h)
  (pullB T (tri T F B) _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (nest F B F T (tri T F B)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri B F T) T F
    B))) (Base6.trans meet nest pullF (carry _ _ F B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest B
    F T T F) (Base6.trans meet nest pullF (carry _ _ B F (Base6.symm meet nest pullF h2)) (Base6.n23 carry pullF pullB
    meet nest B B B F F))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eTBF F)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
    nest T B B B F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T B B B F)) (MetaClose.k1 carry
    pullF pullB meet nest B F (Base6.symm meet nest pullF h1)))))) (Base6.symm meet nest pullF (nest F (tri F F T) B F
    B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F B
    (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T B) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT B)) (MetaClose.k3 carry pullF pullB
    meet nest B F h)))) (nest B F (tri B T T) F B)) (Base6.trans meet nest pullF (carry _ _ B B (Base6.symm meet nest
    pullF (nest F B T T F))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri F B T) T F B)
    (Base6.symm meet nest pullF (nest B F B T (tri T F B))))))))

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `yzy ~ zyz` gives `yyz ~ zxx` -/
theorem FFB_BTT_of_braid (h : K (tri F B F) (tri B F B)) :
    K (tri F F B) (tri B T T) :=
  (Spine.Six.midpull carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest B B B (tri F F B) B) (carry _ _ B B (Base6.symm
    meet nest pullF (Base6.n23 carry pullF pullB meet nest B B F F B)))) (Base6.trans meet nest pullF (Base6.symm meet
    nest pullF (nest B B (tri B F F) B B)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B B
    (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF F))) (nest T B (tri B B F) B B))))
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T B (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B F B) (Base6.trans meet nest pullF (MetaClose.k3 carry
    pullF pullB meet nest B B (Base6.symm meet nest pullF h)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
    meet nest B B F B F)))) (Base6.trans meet nest pullF (carry _ _ B F (Base6.symm meet nest pullF h)) (Base6.trans
    meet nest pullF (Base6.symm meet nest pullF (nest B F B F F)) (MetaClose.k1 carry pullF pullB meet nest F F
    (Base6.symm meet nest pullF h)))))) (Base6.n23 carry pullF pullB meet nest T (tri F B F) F F B)) (Base6.trans meet
    nest pullF (Base6.n23 carry pullF pullB meet nest T F B F (tri F F B)) (Base6.trans meet nest pullF (MetaClose.k3
    carry pullF pullB meet nest T F (Base6.exch_of carry pullF pullB meet nest eBFT B)) (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest T F F F (tri F T B))))))) (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri
    F F F) F T B)) (Base6.symm meet nest pullF (nest T (tri F F F) F T B))) (Base6.trans meet nest pullF (MetaClose.k1
    carry pullF pullB meet nest T B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF
    pullB meet nest T F F F F) (Base6.exch_of carry pullF pullB meet nest eTFB F)) (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest F F h) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F F B F B)) (carry _ _ F B h))))) (Base6.trans meet nest pullF (nest F (tri
    B F B) B T B) (Base6.n23 carry pullF pullB meet nest F (tri B F B) B T B)))) (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F B F B (tri B T B))) (Base6.trans meet nest pullF
    (MetaClose.k1 carry pullF pullB meet nest B (tri B T B) h) (Base6.symm meet nest pullF (Base6.n23 carry pullF
    pullB meet nest (tri B F B) B B T B)))) (Base6.trans meet nest pullF (nest B F B (tri B B T) B) (Base6.trans meet
    nest pullF (carry _ _ B B (Base6.exch_of carry pullF pullB meet nest eFBT T)) (Base6.symm meet nest pullF (nest B
    B B (tri B T T) B))))))))

include carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest in
/-- `yyx ~ xzz` gives `yzy ~ zyz`: `braid_of_FFB_BTT` at the letters renamed -/
theorem braid_of_FFT_TBB (h : K (tri F F T) (tri T B B)) :
    K (tri F B F) (tri B F B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet
    nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri F F
    F))) F) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest
    pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) F) (braid_of_FFB_BTT (F := F) (B := T) (T := B)
    carry pullF pullB eTBF eFBT eBFT eTFB eBTF meet nest h))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `yzy ~ zyz` gives `yyx ~ xzz`: `FFB_BTT_of_braid` at the letters renamed -/
theorem FFT_TBB_of_braid (h : K (tri F B F) (tri B F B)) :
    K (tri F F T) (tri T B B) :=
  (FFB_BTT_of_braid (F := F) (B := T) (T := B) carry pullF pullB eBFT eTFB eBTF eFTB meet nest (Spine.Six.catalyst
    carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F
    (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) F)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri
    F F (tri F F F))) (Base6.symm meet nest pullF eTFB) F) h))

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yzz ~ xxy` gives `yzy ~ zyz`: `braid_of_FFB_BTT` at the letters renamed -/
theorem braid_of_FBB_TTF (h : K (tri F B B) (tri T T F)) :
    K (tri F B F) (tri B F B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet
    nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri F F
    F))) F) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest
    pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) F) (Base6.symm meet nest pullF (braid_of_FFB_BTT (F
    := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT meet nest (Base6.symm meet nest pullF h))))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `yzy ~ zyz` gives `yzz ~ xxy`: `FFB_BTT_of_braid` at the letters renamed -/
theorem FBB_TTF_of_braid (h : K (tri F B F) (tri B F B)) :
    K (tri F B B) (tri T T F) :=
  (Base6.symm meet nest pullF (FFB_BTT_of_braid (F := T) (B := F) (T := B) carry pullF pullB eBTF eFTB eBFT eTFB meet
    nest (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm
    meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) F)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm
    meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) F) (Base6.symm meet nest pullF h))))

include carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest in
/-- `yxx ~ zzy` gives `yzy ~ zyz`: `braid_of_FFB_BTT` at the letters renamed -/
theorem braid_of_FTT_BBF (h : K (tri F T T) (tri B B F)) :
    K (tri F B F) (tri B F B) :=
  (Base6.symm meet nest pullF (braid_of_FFB_BTT (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB
    meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `yzy ~ zyz` gives `yxx ~ zzy`: `FFB_BTT_of_braid` at the letters renamed -/
theorem FTT_BBF_of_braid (h : K (tri F B F) (tri B F B)) :
    K (tri F T T) (tri B B F) :=
  (Base6.symm meet nest pullF (FFB_BTT_of_braid (F := B) (B := F) (T := T) carry pullF pullB eTBF eFBT eTFB eBFT meet
    nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest in
/-- `zyy ~ xxz` gives `yzy ~ zyz`: `braid_of_FFB_BTT` at the letters renamed -/
theorem braid_of_BFF_TTB (h : K (tri B F F) (tri T T B)) :
    K (tri F B F) (tri B F B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eFBT) B)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm
    meet nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B B))) B) (braid_of_FFB_BTT (F := T) (B := B) (T
    := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yzy ~ zyz` gives `zyy ~ xxz`: `FFB_BTT_of_braid` at the letters renamed -/
theorem BFF_TTB_of_braid (h : K (tri F B F) (tri B F B)) :
    K (tri B F F) (tri T T B) :=
  (Base6.symm meet nest pullF (FFB_BTT_of_braid (F := T) (B := B) (T := F) carry pullF pullB eFTB eBTF eFBT eTBF meet
    nest (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm
    meet nest pullF eTBF) (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eTBF) B)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm
    meet nest pullF eTBF) (Base6.refl meet nest pullF (tri B B (tri B B B))) B) h)))

include carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `zzx ~ xyy` gives `yzy ~ zyz`: `braid_of_FFB_BTT` at the letters renamed -/
theorem braid_of_BBT_TFF (h : K (tri B B T) (tri T F F)) :
    K (tri F B F) (tri B F B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eFBT) B)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm
    meet nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B B))) B) (Base6.symm meet nest pullF
    (braid_of_FFB_BTT (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB meet nest h)))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yzy ~ zyz` gives `zzx ~ xyy`: `FFB_BTT_of_braid` at the letters renamed -/
theorem BBT_TFF_of_braid (h : K (tri F B F) (tri B F B)) :
    K (tri B B T) (tri T F F) :=
  (FFB_BTT_of_braid (F := B) (B := T) (T := F) carry pullF pullB eFBT eTBF eFTB eBTF meet nest (Spine.Six.catalyst
    carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri B B
    (tri B B B))) (Base6.symm meet nest pullF eTBF) (Base6.refl meet nest pullF (tri B B (tri B B B))) B)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.refl meet nest pullF (tri
    B B (tri B B B))) (Base6.symm meet nest pullF eTBF) B) (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest in
/-- `yyz ~ xyx` gives `yy.w ~ zz.w` -/
theorem squares_of_FFB_TFT (h : K (tri F F B) (tri T F T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  have h2 : K (tri B B F) (tri T B T) := (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest
    pullF eFTB) T) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri T T (tri T T T)))
    (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest pullF (tri T T (tri T T T))) T) h)
  have h5 : K (tri T T B) (tri F T F) := (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF) (Base6.refl meet nest
    pullF (tri B B (tri B B B))) B) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eFBT)
    (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eFBT) B) h)
  (Spine.Six.flip2BF carry pullF pullB meet nest (pullB F B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (nest T F F F B) (Base6.n23 carry pullF pullB meet nest T F F F B))
    (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB B) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B B)) (carry _ _ F B h)))) (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F T F T B)) (MetaClose.k1 carry
    pullF pullB meet nest T B (Base6.symm meet nest pullF h5))) (Base6.trans meet nest pullF (nest T T B T B)
    (Base6.trans meet nest pullF (carry _ _ T B (Base6.symm meet nest pullF h2)) (Base6.symm meet nest pullF (nest T B
    B F B))))))) w)

include carry pullF pullB eFTB eTFB meet nest in
/-- `yy.w ~ zz.w` gives `yyz ~ xyx` -/
theorem FFB_TFT_of_squares (h : K (tri F F v) (tri B B v))  :
    K (tri F F B) (tri T F T) :=
  (Spine.Six.midpull carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (carry _ _ T B (squares_third carry pullF pullB eTFB meet nest h B)) (Base6.n23 carry
    pullF pullB meet nest T T T B B)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry
    pullF pullB meet nest eFTB B)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T T T B))))
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ F B (Base6.symm meet nest pullF
    (squares_third carry pullF pullB eTFB meet nest h T))) (Base6.symm meet nest pullF (nest F F F T B))) (Base6.trans
    meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T B (squares_third carry pullF pullB eTFB meet nest h
    F)) (nest T T F T B)))))

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yyx ~ zyz` gives `yy.w ~ zz.w`: `squares_of_FFB_TFT` at the letters renamed -/
theorem squares_of_FFT_BFB (h : K (tri F F T) (tri B F B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (squares_of_FFB_TFT (F := F) (B := T) (T
    := B) carry pullF pullB eTBF eFBT eBFT eBTF eFTB meet nest h F) w)

include carry pullF pullB eTFB eBFT eFBT meet nest in
/-- `yy.w ~ zz.w` gives `yyx ~ zyz`: `FFB_TFT_of_squares` at the letters renamed -/
theorem FFT_BFB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F F T) (tri B F B) :=
  (FFB_TFT_of_squares (F := F) (B := T) (T := B) carry pullF pullB eFBT eBFT meet nest (squares_third carry pullF
    pullB eTFB meet nest h F))

include carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest in
/-- `yzy ~ zzx` gives `yy.w ~ zz.w`: `squares_of_FFB_TFT` at the letters renamed -/
theorem squares_of_FBF_BBT (h : K (tri F B F) (tri B B T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (squares_of_FFB_TFT (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eFTB eBTF meet nest (Base6.symm
    meet nest pullF h) F) w))

include carry pullF pullB eBFT eTBF eFBT meet nest in
/-- `yy.w ~ zz.w` gives `yzy ~ zzx`: `FFB_TFT_of_squares` at the letters renamed -/
theorem FBF_BBT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F B F) (tri B B T) :=
  (Base6.symm meet nest pullF (FFB_TFT_of_squares (F := B) (B := T) (T := F) carry pullF pullB eBFT eFBT meet nest
    (squares_third (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF h) F)))

include carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yxy ~ xxz` gives `yy.w ~ zz.w`: `squares_of_FFB_TFT` at the letters renamed -/
theorem squares_of_FTF_TTB (h : K (tri F T F) (tri T T B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest (Base6.symm
    meet nest pullF (squares_of_FFB_TFT (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eFBT eTBF meet
    nest (Base6.symm meet nest pullF h) F)) w))

include carry pullF pullB eFTB eTFB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `yxy ~ xxz`: `FFB_TFT_of_squares` at the letters renamed -/
theorem FTF_TTB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F T F) (tri T T B) :=
  (Base6.symm meet nest pullF (FFB_TFT_of_squares (F := T) (B := B) (T := F) carry pullF pullB eTFB eFTB meet nest
    (Base6.symm meet nest pullF (squares_third (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm
    meet nest pullF h) F))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF meet nest in
/-- `zzy ~ xzx` gives `yy.w ~ zz.w`: `squares_of_FFB_TFT` at the letters renamed -/
theorem squares_of_BBF_TBT (h : K (tri B B F) (tri T B T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_of_FFB_TFT (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eTFB
    eBFT meet nest h w))

include carry pullF pullB eBTF eTBF meet nest in
/-- `yy.w ~ zz.w` gives `zzy ~ xzx`: `FFB_TFT_of_squares` at the letters renamed -/
theorem BBF_TBT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B B F) (tri T B T) :=
  (FFB_TFT_of_squares (F := B) (B := F) (T := T) carry pullF pullB eBTF eTBF meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest in
/-- `zxz ~ xxy` gives `yy.w ~ zz.w`: `squares_of_FFB_TFT` at the letters renamed -/
theorem squares_of_BTB_TTF (h : K (tri B T B) (tri T T F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    (squares_of_FFB_TFT (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eBFT eTFB meet nest (Base6.symm
    meet nest pullF h) F)) w)

include carry pullF pullB eBTF eTFB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `zxz ~ xxy`: `FFB_TFT_of_squares` at the letters renamed -/
theorem BTB_TTF_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B T B) (tri T T F) :=
  (Base6.symm meet nest pullF (FFB_TFT_of_squares (F := T) (B := F) (T := B) carry pullF pullB eTBF eBTF meet nest
    (Base6.symm meet nest pullF (squares_third carry pullF pullB eTFB meet nest h F))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yyz ~ xzy` gives `yyy ~ zxz` -/
theorem cube_of_FFB_TBF (h : K (tri F F B) (tri T B F)) :
    K (tri F F F) (tri B T B) :=
  have h1 : K (tri F F T) (tri B T F) := (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri
    F F F))) (Base6.symm meet nest pullF eTFB) F) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eBFT) (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) F) h)
  have h3 : K (tri B B T) (tri F T B) := (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest
    pullF (tri T T (tri T T T))) T) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eFTB)
    (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm meet nest pullF eBTF) T) (Spine.Six.catalyst carry
    pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F
    F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) F) (Spine.Six.conj_tri
    carry pullF pullB meet nest (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eTFB) (Base6.refl meet
    nest pullF (tri F F (tri F F F))) F) h))
  have h5 : K (tri T T B) (tri F B T) := (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF) (Base6.refl meet nest
    pullF (tri B B (tri B B B))) B) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eFBT)
    (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eTBF) B) h)
  (pullB B T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F F F B
    T) (Base6.n23 carry pullF pullB meet nest F F F B T)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
    meet nest F F (Base6.symm meet nest pullF h5)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
    carry pullF pullB meet nest F F T T B)) (Base6.symm meet nest pullF (nest F F T T B))))) (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T B h1) (Base6.trans meet nest pullF
    (nest B T F T B) (Base6.n23 carry pullF pullB meet nest B T F T B))) (Base6.trans meet nest pullF (MetaClose.k3
    carry pullF pullB meet nest B T (Base6.symm meet nest pullF h3)) (Base6.trans meet nest pullF (Base6.symm meet
    nest pullF (Base6.n23 carry pullF pullB meet nest B T B B T)) (Base6.symm meet nest pullF (nest B T B B T)))))))

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yyy ~ zxz` gives `yyz ~ xzy` -/
theorem FFB_TBF_of_cube (h : K (tri F F F) (tri B T B)) :
    K (tri F F B) (tri T B F) :=
  have h2 : K (tri B B B) (tri F T F) := (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest
    pullF eBTF) T) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eFTB) (Base6.refl meet
    nest pullF (tri T T (tri T T T))) (Base6.symm meet nest pullF eFTB) T) h)
  have h5 : K (tri T T T) (tri B F B) := (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest
    pullF eTBF) B) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri B B (tri B B B)))
    (Base6.symm meet nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B B))) B) h)
  (pullB B B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F F B B
    B) (Base6.n23 carry pullF pullB meet nest F F B B B)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
    meet nest F F h2) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
    nest eBFT F)) (MetaClose.k3 carry pullF pullB meet nest B F h)))) (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F B T B)) (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF (nest B F B T B)) (MetaClose.k1 carry pullF pullB meet nest T B (Base6.symm meet
    nest pullF h5)))) (Base6.trans meet nest pullF (nest T T T T B) (Base6.trans meet nest pullF (carry _ _ T B h5)
    (Base6.symm meet nest pullF (nest T B F B B)))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yyx ~ zxy` gives `yyy ~ zxz`: `cube_of_FFB_TBF` at the letters renamed -/
theorem cube_of_FFT_BTF (h : K (tri F F T) (tri B T F)) :
    K (tri F F F) (tri B T B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet
    nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF
    (tri F F (tri F F F))) F) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eBFT)
    (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) F) (cube_of_FFB_TBF (F := F) (B := T) (T := B)
    carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yyy ~ zxz` gives `yyx ~ zxy`: `FFB_TBF_of_cube` at the letters renamed -/
theorem FFT_BTF_of_cube (h : K (tri F F F) (tri B T B)) :
    K (tri F F T) (tri B T F) :=
  (FFB_TBF_of_cube (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eTFB eBTF eFTB meet nest (Spine.Six.catalyst
    carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F
    (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F
    F))) F) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest
    pullF eBFT) (Base6.symm meet nest pullF eTFB) F) h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yzx ~ xxz` gives `yyy ~ zxz`: `cube_of_FFB_TBF` at the letters renamed -/
theorem cube_of_FBT_TTB (h : K (tri F B T) (tri T T B)) :
    K (tri F F F) (tri B T B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eFBT) (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eFBT) B) (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eTBF)
    (Base6.refl meet nest pullF (tri B B (tri B B B))) B) (cube_of_FFB_TBF (F := T) (B := B) (T := F) carry pullF
    pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest in
/-- `yyy ~ zxz` gives `yzx ~ xxz`: `FFB_TBF_of_cube` at the letters renamed -/
theorem FBT_TTB_of_cube (h : K (tri F F F) (tri B T B)) :
    K (tri F B T) (tri T T B) :=
  (Base6.symm meet nest pullF (FFB_TBF_of_cube (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eBTF eFBT eTBF
    meet nest (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest
    (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF) B)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm
    meet nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B B))) B) h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yxz ~ zzx` gives `yyy ~ zxz`: `cube_of_FFB_TBF` at the letters renamed -/
theorem cube_of_FTB_BBT (h : K (tri F T B) (tri B B T)) :
    K (tri F F F) (tri B T B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eFBT) (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eFBT) B) (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eTBF)
    (Base6.refl meet nest pullF (tri B B (tri B B B))) B) (Spine.Six.catalyst carry pullF pullB meet nest
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF
    eTFB) (Base6.symm meet nest pullF eTFB) F) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest
    pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) F)
    (cube_of_FFB_TBF (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest (Base6.symm
    meet nest pullF h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF meet nest in
/-- `yyy ~ zxz` gives `yxz ~ zzx`: `FFB_TBF_of_cube` at the letters renamed -/
theorem FTB_BBT_of_cube (h : K (tri F F F) (tri B T B)) :
    K (tri F T B) (tri B B T) :=
  (Base6.symm meet nest pullF (FFB_TBF_of_cube (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eTBF eFTB eBTF
    meet nest (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest
    (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF) T)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm
    meet nest pullF eFTB) (Base6.refl meet nest pullF (tri T T (tri T T T))) T) (Spine.Six.catalyst carry pullF pullB
    meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F)))
    (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) F)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF
    eBFT) (Base6.symm meet nest pullF eTFB) F) h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `zyx ~ xxy` gives `yyy ~ zxz`: `cube_of_FFB_TBF` at the letters renamed -/
theorem cube_of_BFT_TTF (h : K (tri B F T) (tri T T F)) :
    K (tri F F F) (tri B T B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eFTB) (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eFTB) T) (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest pullF (tri T T (tri T T T)))
    (Base6.symm meet nest pullF eBTF) T) (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest
    pullF eBFT) F) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F)))
    (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) F) (cube_of_FFB_TBF (F := T)
    (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest (Base6.symm meet nest pullF h))))

include carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yyy ~ zxz` gives `zyx ~ xxy`: `FFB_TBF_of_cube` at the letters renamed -/
theorem BFT_TTF_of_cube (h : K (tri F F F) (tri B T B)) :
    K (tri B F T) (tri T T F) :=
  (Base6.symm meet nest pullF (FFB_TBF_of_cube (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eFTB eBFT eTFB
    meet nest (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest
    (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF) B)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eFBT) (Base6.refl meet nest pullF (tri
    B B (tri B B B))) (Base6.symm meet nest pullF eFBT) B) (Spine.Six.catalyst carry pullF pullB meet nest
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) F) (Spine.Six.conj_tri
    carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) (Base6.symm meet
    nest pullF eTFB) F) h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `zzy ~ xyz` gives `yyy ~ zxz`: `cube_of_FFB_TBF` at the letters renamed -/
theorem cube_of_BBF_TFB (h : K (tri B B F) (tri T F B)) :
    K (tri F F F) (tri B T B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eFTB) (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eFTB) T) (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest pullF (tri T T (tri T T T)))
    (Base6.symm meet nest pullF eBTF) T) (cube_of_FFB_TBF (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF
    eFBT eTFB eBFT meet nest h))

include carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest in
/-- `yyy ~ zxz` gives `zzy ~ xyz`: `FFB_TBF_of_cube` at the letters renamed -/
theorem BBF_TFB_of_cube (h : K (tri F F F) (tri B T B)) :
    K (tri B B F) (tri T F B) :=
  (FFB_TBF_of_cube (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eFBT eTFB eBFT meet nest (Spine.Six.catalyst
    carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF)
    (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF) T) (Spine.Six.conj_tri carry pullF pullB meet
    nest (Base6.symm meet nest pullF eFTB) (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm meet nest
    pullF eFTB) T) h))

include carry pullF pullB eBFT meet nest in
/-- `yyz ~ xxz` gives `yy.w ~ zz.w` -/
theorem squares_of_FFB_TTB (h : K (tri F F B) (tri T T B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (Spine.Six.tail2 carry pullF pullB meet
    nest (Spine.Six.tail2 carry pullF pullB meet nest h B) w) w)

include carry pullF pullB eTFB meet nest in
/-- `yy.w ~ zz.w` gives `yyz ~ xxz` -/
theorem FFB_TTB_of_squares (h : K (tri F F v) (tri B B v))  :
    K (tri F F B) (tri T T B) :=
  (squares_third carry pullF pullB eTFB meet nest h B)

include carry pullF pullB eTFB eBFT meet nest in
/-- `yyx ~ zzx` gives `yy.w ~ zz.w`: `squares_of_FFB_TTB` at the letters renamed -/
theorem squares_of_FFT_BBT (h : K (tri F F T) (tri B B T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (squares_of_FFB_TTB (F := F) (B := T) (T
    := B) carry pullF pullB eTFB meet nest h F) w)

include carry pullF pullB eTFB eBFT meet nest in
/-- `yy.w ~ zz.w` gives `yyx ~ zzx`: `FFB_TTB_of_squares` at the letters renamed -/
theorem FFT_BBT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F F T) (tri B B T) :=
  (FFB_TTB_of_squares (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (squares_third carry pullF pullB
    eTFB meet nest h F))

include carry pullF pullB eFBT meet nest in
/-- `zzy ~ xxy` gives `yy.w ~ zz.w`: `squares_of_FFB_TTB` at the letters renamed -/
theorem squares_of_BBF_TTF (h : K (tri B B F) (tri T T F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_of_FFB_TTB (F := B) (B := F) (T := T) carry pullF pullB eFBT meet nest h w))

include carry pullF pullB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `zzy ~ xxy`: `FFB_TTB_of_squares` at the letters renamed -/
theorem BBF_TTF_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B B F) (tri T T F) :=
  (FFB_TTB_of_squares (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eFTB eBFT meet nest in
/-- `yzy ~ yxz` gives `yy.w ~ zz.w` -/
theorem squares_of_FBF_FTB (h : K (tri F B F) (tri F T B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (Spine.Six.flip2BF carry pullF pullB meet
    nest (pullB T B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F
    F F T B) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T B) (Base6.symm meet nest
    pullF (Base6.exch_of carry pullF pullB meet nest eBFT B)))) (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest B F F F B)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (nest B F F F B)) (MetaClose.k1 carry pullF pullB meet nest F B (Spine.Six.flip2BF carry pullF pullB meet nest h
    F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T B F F B) (Base6.trans meet nest pullF
    (carry _ _ T B (Spine.Six.flip2BF carry pullF pullB meet nest h F)) (Base6.n23 carry pullF pullB meet nest T T B F
    B))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T
    (Spine.Six.flip2BF carry pullF pullB meet nest h B)) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
    meet nest eFTB B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
    nest F T T T B)) (Base6.symm meet nest pullF (nest F T T T B))))))) w) w)

include carry pullF pullB eTFB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `yzy ~ yxz` -/
theorem FBF_FTB_of_squares (h : K (tri F F v) (tri B B v))  :
    K (tri F B F) (tri F T B) :=
  (Spine.Six.midpull carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F B F B)) (MetaClose.k1 carry pullF pullB meet
    nest F B (Spine.Six.tail2 carry pullF pullB meet nest h B))) (Base6.trans meet nest pullF (nest B B B F B)
    (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B F B) (Base6.symm meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eTBF B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B B B B)) (carry _ _ T B (squares_third (F :=
    B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF h) B))) (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF (nest T T T B B)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB
    meet nest B B (Base6.symm meet nest pullF (squares_third carry pullF pullB eTFB meet nest h T))) (nest F F T B
    B))))))

include carry pullF pullB eTFB eBFT eFBT meet nest in
/-- `yzx ~ yxy` gives `yy.w ~ zz.w`: `squares_of_FBF_FTB` at the letters renamed -/
theorem squares_of_FBT_FTF (h : K (tri F B T) (tri F T F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (squares_of_FBF_FTB (F := F) (B := T) (T
    := B) carry pullF pullB eFBT eTFB meet nest (Base6.symm meet nest pullF h) F) w)

include carry pullF pullB eBTF eTFB eBFT meet nest in
/-- `yy.w ~ zz.w` gives `yzx ~ yxy`: `FBF_FTB_of_squares` at the letters renamed -/
theorem FBT_FTF_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F B T) (tri F T F) :=
  (Base6.symm meet nest pullF (FBF_FTB_of_squares (F := F) (B := T) (T := B) carry pullF pullB eBFT eBTF meet nest
    (squares_third carry pullF pullB eTFB meet nest h F)))

include carry pullF pullB eBTF eFBT meet nest in
/-- `zyz ~ zxy` gives `yy.w ~ zz.w`: `squares_of_FBF_FTB` at the letters renamed -/
theorem squares_of_BFB_BTF (h : K (tri B F B) (tri B T F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_of_FBF_FTB (F := B) (B := F) (T := T) carry pullF pullB eBTF eFBT meet nest h
    w))

include carry pullF pullB eTFB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `zyz ~ zxy`: `FBF_FTB_of_squares` at the letters renamed -/
theorem BFB_BTF_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B F B) (tri B T F) :=
  (FBF_FTB_of_squares (F := B) (B := F) (T := T) carry pullF pullB eTBF eTFB meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBFT eTBF eFBT meet nest in
/-- `zyx ~ zxz` gives `yy.w ~ zz.w`: `squares_of_FBF_FTB` at the letters renamed -/
theorem squares_of_BFT_BTB (h : K (tri B F T) (tri B T B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (squares_of_FBF_FTB (F := B) (B := T) (T := F) carry pullF pullB eBFT eTBF meet nest (Base6.symm meet nest pullF
    h) F) w))

include carry pullF pullB eFTB eTBF eFBT meet nest in
/-- `yy.w ~ zz.w` gives `zyx ~ zxz`: `FBF_FTB_of_squares` at the letters renamed -/
theorem BFT_BTB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B F T) (tri B T B) :=
  (Base6.symm meet nest pullF (FBF_FTB_of_squares (F := B) (B := T) (T := F) carry pullF pullB eFBT eFTB meet nest
    (squares_third (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF h) F)))

include carry pullF pullB eBTF eTFB eFBT meet nest in
/-- `xyz ~ xzx` gives `yy.w ~ zz.w`: `squares_of_FBF_FTB` at the letters renamed -/
theorem squares_of_TFB_TBT (h : K (tri T F B) (tri T B T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest (Base6.symm
    meet nest pullF (squares_of_FBF_FTB (F := T) (B := B) (T := F) carry pullF pullB eTFB eBTF meet nest (Base6.symm
    meet nest pullF h) F)) w))

include carry pullF pullB eFTB eTBF eFBT meet nest in
/-- `yy.w ~ zz.w` gives `xyz ~ xzx`: `FBF_FTB_of_squares` at the letters renamed -/
theorem TFB_TBT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri T F B) (tri T B T) :=
  (Base6.symm meet nest pullF (FBF_FTB_of_squares (F := T) (B := B) (T := F) carry pullF pullB eFTB eFBT meet nest
    (Base6.symm meet nest pullF (squares_third (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm
    meet nest pullF h) F))))

include carry pullF pullB eFTB eBFT eTBF meet nest in
/-- `xyx ~ xzy` gives `yy.w ~ zz.w`: `squares_of_FBF_FTB` at the letters renamed -/
theorem squares_of_TFT_TBF (h : K (tri T F T) (tri T B F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    (squares_of_FBF_FTB (F := T) (B := F) (T := B) carry pullF pullB eTBF eFTB meet nest h F)) w)

include carry pullF pullB eBTF eTFB eBFT meet nest in
/-- `yy.w ~ zz.w` gives `xyx ~ xzy`: `FBF_FTB_of_squares` at the letters renamed -/
theorem TFT_TBF_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri T F T) (tri T B F) :=
  (FBF_FTB_of_squares (F := T) (B := F) (T := B) carry pullF pullB eBTF eBFT meet nest (Base6.symm meet nest pullF
    (squares_third carry pullF pullB eTFB meet nest h F)))

include carry pullF pullB eBFT meet nest in
/-- `yxy ~ xyx` gives `yzy ~ zyz`, the letters carried by cubes -/
theorem braid_of_FTF_TFT (h : K (tri F T F) (tri T F T)) :
    K (tri F B F) (tri B F B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet
    nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri F F
    F))) F) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eBFT) (Base6.refl meet nest
    pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) F) h)

include carry pullF pullB eTFB meet nest in
/-- `yzy ~ zyz` gives `yxy ~ xyx`, the letters carried by cubes -/
theorem FTF_TFT_of_braid (h : K (tri F B F) (tri B F B)) :
    K (tri F T F) (tri T F T) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet
    nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F
    F))) F) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest
    pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) F) h)

include carry pullF pullB eFBT meet nest in
/-- `zxz ~ xzx` gives `yzy ~ zyz`, the letters carried by cubes -/
theorem braid_of_BTB_TBT (h : K (tri B T B) (tri T B T)) :
    K (tri F B F) (tri B F B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eFBT) B)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm
    meet nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B B))) B) (Base6.symm meet nest pullF h))

include carry pullF pullB eTBF meet nest in
/-- `yzy ~ zyz` gives `zxz ~ xzx`, the letters carried by cubes -/
theorem BTB_TBT_of_braid (h : K (tri F B F) (tri B F B)) :
    K (tri B T B) (tri T B T) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet
    nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eTBF) (Base6.refl meet nest pullF (tri B B (tri B B
    B))) B) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.refl meet nest
    pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eTBF) B) (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eTFB eBFT meet nest in
/-- `yzy ~ zxy` gives `yy.w ~ zz.w` -/
theorem squares_of_FBF_BTF (h : K (tri F B F) (tri B T F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (Spine.Six.flip2BF carry pullF pullB meet
    nest (pullB F B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T
    F F F B) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F F B) (Base6.exch_of carry pullF
    pullB meet nest eTFB B))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F
    (Spine.Six.tail2 carry pullF pullB meet nest h B)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F F B T B)) (carry _ _ F B (Spine.Six.tail2 carry pullF pullB meet nest h
    T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F B T T B))
    (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T B (Spine.Six.tail2 carry pullF pullB meet
    nest h T)) (nest B T T T B))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF
    pullB meet nest B T T T B) (Base6.exch_of carry pullF pullB meet nest eBTF B)) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F B)) (Base6.symm meet nest pullF (nest T
    T T F B))))))) w) w)

include carry pullF pullB eFBT meet nest in
/-- `yy.w ~ zz.w` gives `yzy ~ zxy` -/
theorem FBF_BTF_of_squares (h : K (tri F F v) (tri B B v))  :
    K (tri F B F) (tri B T F) :=
  (pullF B B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
    carry pullF pullB meet nest B B F B F)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B B F B F))
    (MetaClose.k1 carry pullF pullB meet nest B F (Base6.symm meet nest pullF (Spine.Six.tail2 carry pullF pullB meet
    nest h F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F F F B F) (carry _ _ F F
    (Spine.Six.tail2 carry pullF pullB meet nest h B))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
    nest F B B B F) (Base6.exch_of carry pullF pullB meet nest eFBT F)))))

include carry pullF pullB eBTF eFTB eBFT eFBT meet nest in
/-- `yzx ~ xyx` gives `yy.w ~ zz.w`: `squares_of_FBF_BTF` at the letters renamed -/
theorem squares_of_FBT_TFT (h : K (tri F B T) (tri T F T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    (squares_of_FBF_BTF (F := T) (B := F) (T := B) carry pullF pullB eFBT eBTF eFTB meet nest (Base6.symm meet nest
    pullF h) F)) w)

include carry pullF pullB eTFB meet nest in
/-- `yy.w ~ zz.w` gives `yzx ~ xyx`: `FBF_BTF_of_squares` at the letters renamed -/
theorem FBT_TFT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F B T) (tri T F T) :=
  (Base6.symm meet nest pullF (FBF_BTF_of_squares (F := T) (B := F) (T := B) carry pullF pullB eTFB meet nest
    (Base6.symm meet nest pullF (squares_third carry pullF pullB eTFB meet nest h F))))

include carry pullF pullB eTFB eBFT eTBF meet nest in
/-- `yxy ~ xzy` gives `yy.w ~ zz.w`: `squares_of_FBF_BTF` at the letters renamed -/
theorem squares_of_FTF_TBF (h : K (tri F T F) (tri T B F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (squares_of_FBF_BTF (F := F) (B := T) (T
    := B) carry pullF pullB eTBF eBFT eTFB meet nest h F) w)

include carry pullF pullB eFTB eTFB meet nest in
/-- `yy.w ~ zz.w` gives `yxy ~ xzy`: `FBF_BTF_of_squares` at the letters renamed -/
theorem FTF_TBF_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F T F) (tri T B F) :=
  (FBF_BTF_of_squares (F := F) (B := T) (T := B) carry pullF pullB eFTB meet nest (squares_third carry pullF pullB
    eTFB meet nest h F))

include carry pullF pullB eFTB eTBF eFBT meet nest in
/-- `yxz ~ zyz` gives `yy.w ~ zz.w`: `squares_of_FBF_BTF` at the letters renamed -/
theorem squares_of_FTB_BFB (h : K (tri F T B) (tri B F B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_of_FBF_BTF (F := B) (B := F) (T := T) carry pullF pullB eFTB eTBF eFBT meet
    nest (Base6.symm meet nest pullF h) w))

include carry pullF pullB eBFT meet nest in
/-- `yy.w ~ zz.w` gives `yxz ~ zyz`: `FBF_BTF_of_squares` at the letters renamed -/
theorem FTB_BFB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F T B) (tri B F B) :=
  (Base6.symm meet nest pullF (FBF_BTF_of_squares (F := B) (B := F) (T := T) carry pullF pullB eBFT meet nest
    (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eBFT eFBT meet nest in
/-- `zyx ~ xzx` gives `yy.w ~ zz.w`: `squares_of_FBF_BTF` at the letters renamed -/
theorem squares_of_BFT_TBT (h : K (tri B F T) (tri T B T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest (Base6.symm
    meet nest pullF (squares_of_FBF_BTF (F := T) (B := B) (T := F) carry pullF pullB eBFT eFTB eBTF meet nest
    (Base6.symm meet nest pullF h) F)) w))

include carry pullF pullB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `zyx ~ xzx`: `FBF_BTF_of_squares` at the letters renamed -/
theorem BFT_TBT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B F T) (tri T B T) :=
  (Base6.symm meet nest pullF (FBF_BTF_of_squares (F := T) (B := B) (T := F) carry pullF pullB eTBF meet nest
    (Base6.symm meet nest pullF (squares_third (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm
    meet nest pullF h) F))))

include carry pullF pullB eTFB eTBF eFBT meet nest in
/-- `zxz ~ xyz` gives `yy.w ~ zz.w`: `squares_of_FBF_BTF` at the letters renamed -/
theorem squares_of_BTB_TFB (h : K (tri B T B) (tri T F B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (squares_of_FBF_BTF (F := B) (B := T) (T := F) carry pullF pullB eTFB eFBT eTBF meet nest h F) w))

include carry pullF pullB eBTF eTBF meet nest in
/-- `yy.w ~ zz.w` gives `zxz ~ xyz`: `FBF_BTF_of_squares` at the letters renamed -/
theorem BTB_TFB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B T B) (tri T F B) :=
  (FBF_BTF_of_squares (F := B) (B := T) (T := F) carry pullF pullB eBTF meet nest (squares_third (F := B) (B := F) (T
    := T) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF h) F))

include carry pullF pullB eBTF eFBT meet nest in
/-- `yzy ~ xyy` gives `yy.w ~ zz.w` -/
theorem squares_of_FBF_TFF (h : K (tri F B F) (tri T F F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (Spine.Six.flip2BF carry pullF pullB meet nest (pullB T B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (nest B B B T B) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
    nest B B B T B) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT B)))) (Base6.trans
    meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B B B)) (Base6.trans meet
    nest pullF (Base6.symm meet nest pullF (nest F B B B B)) (MetaClose.k1 carry pullF pullB meet nest B B
    (Spine.Six.tail2 carry pullF pullB meet nest h B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (nest T F B B B) (Base6.trans meet nest pullF (carry _ _ T B (Spine.Six.tail2 carry pullF pullB meet nest h B))
    (Base6.n23 carry pullF pullB meet nest T T F B B))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest T T (Spine.Six.tail2 carry pullF pullB meet nest h B)) (Base6.symm meet
    nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF B))) (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest B T T T B)) (Base6.symm meet nest pullF (nest B T T T B))))))) w) w))

include carry pullF pullB eTFB meet nest in
/-- `yy.w ~ zz.w` gives `yzy ~ xyy` -/
theorem FBF_TFF_of_squares (h : K (tri F F v) (tri B B v))  :
    K (tri F B F) (tri T F F) :=
  (pullB F B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F B F F
    B) (Base6.n23 carry pullF pullB meet nest F B F F B)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
    meet nest F B (Spine.Six.tail2 carry pullF pullB meet nest h B)) (Base6.symm meet nest pullF (Base6.n23 carry
    pullF pullB meet nest F B B B B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ F B
    (Base6.symm meet nest pullF (Spine.Six.tail2 carry pullF pullB meet nest h B))) (Base6.n23 carry pullF pullB meet
    nest F F F B B)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
    nest eTFB B)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F
    F F B)) (Base6.symm meet nest pullF (nest T F F F B)))))))

include carry pullF pullB eBTF eTFB eFBT meet nest in
/-- `yzz ~ zxz` gives `yy.w ~ zz.w`: `squares_of_FBF_TFF` at the letters renamed -/
theorem squares_of_FBB_BTB (h : K (tri F B B) (tri B T B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (squares_of_FBF_TFF (F := B) (B := T) (T := F) carry pullF pullB eTFB eBTF meet nest (Base6.symm meet nest pullF
    h) F) w))

include carry pullF pullB eTBF eFBT meet nest in
/-- `yy.w ~ zz.w` gives `yzz ~ zxz`: `FBF_TFF_of_squares` at the letters renamed -/
theorem FBB_BTB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F B B) (tri B T B) :=
  (Base6.symm meet nest pullF (FBF_TFF_of_squares (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (squares_third (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF h) F)))

include carry pullF pullB eFTB eBFT eTBF meet nest in
/-- `yxy ~ zyy` gives `yy.w ~ zz.w`: `squares_of_FBF_TFF` at the letters renamed -/
theorem squares_of_FTF_BFF (h : K (tri F T F) (tri B F F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (squares_of_FBF_TFF (F := F) (B := T) (T
    := B) carry pullF pullB eTBF eFTB meet nest h F) w)

include carry pullF pullB eTFB eBFT meet nest in
/-- `yy.w ~ zz.w` gives `yxy ~ zyy`: `FBF_TFF_of_squares` at the letters renamed -/
theorem FTF_BFF_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F T F) (tri B F F) :=
  (FBF_TFF_of_squares (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (squares_third carry pullF pullB
    eTFB meet nest h F))

include carry pullF pullB eBFT eTBF eFBT meet nest in
/-- `yxx ~ xzx` gives `yy.w ~ zz.w`: `squares_of_FBF_TFF` at the letters renamed -/
theorem squares_of_FTT_TBT (h : K (tri F T T) (tri T B T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest (Base6.symm
    meet nest pullF (squares_of_FBF_TFF (F := T) (B := B) (T := F) carry pullF pullB eBFT eTBF meet nest (Base6.symm
    meet nest pullF h) F)) w))

include carry pullF pullB eFTB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `yxx ~ xzx`: `FBF_TFF_of_squares` at the letters renamed -/
theorem FTT_TBT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F T T) (tri T B T) :=
  (Base6.symm meet nest pullF (FBF_TFF_of_squares (F := T) (B := B) (T := F) carry pullF pullB eFTB meet nest
    (Base6.symm meet nest pullF (squares_third (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm
    meet nest pullF h) F))))

include carry pullF pullB eFTB eBFT meet nest in
/-- `zyz ~ xzz` gives `yy.w ~ zz.w`: `squares_of_FBF_TFF` at the letters renamed -/
theorem squares_of_BFB_TBB (h : K (tri B F B) (tri T B B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_of_FBF_TFF (F := B) (B := F) (T := T) carry pullF pullB eFTB eBFT meet nest h
    w))

include carry pullF pullB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `zyz ~ xzz`: `FBF_TFF_of_squares` at the letters renamed -/
theorem BFB_TBB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B F B) (tri T B B) :=
  (FBF_TFF_of_squares (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eTFB eBFT eFBT meet nest in
/-- `zxx ~ xyx` gives `yy.w ~ zz.w`: `squares_of_FBF_TFF` at the letters renamed -/
theorem squares_of_BTT_TFT (h : K (tri B T T) (tri T F T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    (squares_of_FBF_TFF (F := T) (B := F) (T := B) carry pullF pullB eFBT eTFB meet nest (Base6.symm meet nest pullF
    h) F)) w)

include carry pullF pullB eBTF eTFB meet nest in
/-- `yy.w ~ zz.w` gives `zxx ~ xyx`: `FBF_TFF_of_squares` at the letters renamed -/
theorem BTT_TFT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B T T) (tri T F T) :=
  (Base6.symm meet nest pullF (FBF_TFF_of_squares (F := T) (B := F) (T := B) carry pullF pullB eBTF meet nest
    (Base6.symm meet nest pullF (squares_third carry pullF pullB eTFB meet nest h F))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yzy ~ xzz` gives `yy.w ~ zz.w` -/
theorem squares_of_FBF_TBB (h : K (tri F B F) (tri T B B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  have h1 : K (tri F T F) (tri B T T) := (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB)
    (Base6.refl meet nest pullF (tri F F (tri F F F))) F) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm
    meet nest pullF eBFT) (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eTFB) F) h)
  have h2 : K (tri B F B) (tri T F F) := (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest
    pullF eBTF) T) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri T T (tri T T T)))
    (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eFTB) T) h)
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (Spine.Six.flip2BF carry pullF pullB meet nest (pullB F B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (nest B B B F B) (Base6.n23 carry pullF pullB meet nest B B B F B))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF B))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B B B B))
    (Base6.symm meet nest pullF (nest T B B B B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (MetaClose.k1 carry pullF pullB meet nest B B (Base6.symm meet nest pullF h)) (nest F B F B B)) (Base6.trans meet
    nest pullF (carry _ _ F B h2) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F T F F B))
    (MetaClose.k1 carry pullF pullB meet nest F B h1)))))) w) w))

include carry pullF pullB eTFB meet nest in
/-- `yy.w ~ zz.w` gives `yzy ~ xzz` -/
theorem FBF_TBB_of_squares (h : K (tri F F v) (tri B B v))  :
    K (tri F B F) (tri T B B) :=
  (pullB F B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F B F F
    B) (Base6.n23 carry pullF pullB meet nest F B F F B)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
    meet nest F B (Spine.Six.tail2 carry pullF pullB meet nest h B)) (Base6.trans meet nest pullF (Base6.symm meet
    nest pullF (Base6.n23 carry pullF pullB meet nest F B B B B)) (carry _ _ F B (Base6.symm meet nest pullF
    (Spine.Six.tail2 carry pullF pullB meet nest h B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F F F B B) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
    meet nest eTFB B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
    nest T F F F B)) (Base6.trans meet nest pullF (carry _ _ T B (Spine.Six.tail2 carry pullF pullB meet nest h F))
    (Base6.symm meet nest pullF (nest T B B F B)))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yzz ~ xzx` gives `yy.w ~ zz.w`: `squares_of_FBF_TBB` at the letters renamed -/
theorem squares_of_FBB_TBT (h : K (tri F B B) (tri T B T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest (Base6.symm
    meet nest pullF (squares_of_FBF_TBB (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
    meet nest (Base6.symm meet nest pullF h) F)) w))

include carry pullF pullB eFTB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `yzz ~ xzx`: `FBF_TBB_of_squares` at the letters renamed -/
theorem FBB_TBT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F B B) (tri T B T) :=
  (Base6.symm meet nest pullF (FBF_TBB_of_squares (F := T) (B := B) (T := F) carry pullF pullB eFTB meet nest
    (Base6.symm meet nest pullF (squares_third (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm
    meet nest pullF h) F))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yxy ~ zxx` gives `yy.w ~ zz.w`: `squares_of_FBF_TBB` at the letters renamed -/
theorem squares_of_FTF_BTT (h : K (tri F T F) (tri B T T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (squares_of_FBF_TBB (F := F) (B := T) (T
    := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h F) w)

include carry pullF pullB eTFB eBFT meet nest in
/-- `yy.w ~ zz.w` gives `yxy ~ zxx`: `FBF_TBB_of_squares` at the letters renamed -/
theorem FTF_BTT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F T F) (tri B T T) :=
  (FBF_TBB_of_squares (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (squares_third carry pullF pullB
    eTFB meet nest h F))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yxx ~ zxz` gives `yy.w ~ zz.w`: `squares_of_FBF_TBB` at the letters renamed -/
theorem squares_of_FTT_BTB (h : K (tri F T T) (tri B T B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (squares_of_FBF_TBB (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest
    (Base6.symm meet nest pullF h) F) w))

include carry pullF pullB eTBF eFBT meet nest in
/-- `yy.w ~ zz.w` gives `yxx ~ zxz`: `FBF_TBB_of_squares` at the letters renamed -/
theorem FTT_BTB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F T T) (tri B T B) :=
  (Base6.symm meet nest pullF (FBF_TBB_of_squares (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (squares_third (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF h) F)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `zyy ~ xyx` gives `yy.w ~ zz.w`: `squares_of_FBF_TBB` at the letters renamed -/
theorem squares_of_BFF_TFT (h : K (tri B F F) (tri T F T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    (squares_of_FBF_TBB (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest
    (Base6.symm meet nest pullF h) F)) w)

include carry pullF pullB eBTF eTFB meet nest in
/-- `yy.w ~ zz.w` gives `zyy ~ xyx`: `FBF_TBB_of_squares` at the letters renamed -/
theorem BFF_TFT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B F F) (tri T F T) :=
  (Base6.symm meet nest pullF (FBF_TBB_of_squares (F := T) (B := F) (T := B) carry pullF pullB eBTF meet nest
    (Base6.symm meet nest pullF (squares_third carry pullF pullB eTFB meet nest h F))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `zyz ~ xyy` gives `yy.w ~ zz.w`: `squares_of_FBF_TBB` at the letters renamed -/
theorem squares_of_BFB_TFF (h : K (tri B F B) (tri T F F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_of_FBF_TBB (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT
    eTFB eBFT meet nest h w))

include carry pullF pullB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `zyz ~ xyy`: `FBF_TBB_of_squares` at the letters renamed -/
theorem BFB_TFF_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B F B) (tri T F F) :=
  (FBF_TBB_of_squares (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eFBT meet nest in
/-- `yzz ~ yxx` gives `yy.w ~ zz.w` -/
theorem squares_of_FBB_FTT (h : K (tri F B B) (tri F T T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (Spine.Six.tail2 carry pullF pullB meet nest (Spine.Six.flip2BF carry pullF pullB meet nest h B) w) w))

include carry pullF pullB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `yzz ~ yxx` -/
theorem FBB_FTT_of_squares (h : K (tri F F v) (tri B B v))  :
    K (tri F B B) (tri F T T) :=
  (pullB B B _ _ (Base6.trans meet nest pullF (nest F B B B B) (Base6.trans meet nest pullF (carry _ _ F B
    (squares_third (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF h) B))
    (Base6.symm meet nest pullF (nest F T T B B)))))

include carry pullF pullB eBFT meet nest in
/-- `zyy ~ zxx` gives `yy.w ~ zz.w`: `squares_of_FBB_FTT` at the letters renamed -/
theorem squares_of_BFF_BTT (h : K (tri B F F) (tri B T T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_of_FBB_FTT (F := B) (B := F) (T := T) carry pullF pullB eBFT meet nest h w))

include carry pullF pullB eTFB meet nest in
/-- `yy.w ~ zz.w` gives `zyy ~ zxx`: `FBB_FTT_of_squares` at the letters renamed -/
theorem BFF_BTT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B F F) (tri B T T) :=
  (FBB_FTT_of_squares (F := B) (B := F) (T := T) carry pullF pullB eTFB meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eTFB eBFT meet nest in
/-- `xyy ~ xzz` gives `yy.w ~ zz.w`: `squares_of_FBB_FTT` at the letters renamed -/
theorem squares_of_TFF_TBB (h : K (tri T F F) (tri T B B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    (squares_of_FBB_FTT (F := T) (B := F) (T := B) carry pullF pullB eTFB meet nest h F)) w)

include carry pullF pullB eTFB eBFT meet nest in
/-- `yy.w ~ zz.w` gives `xyy ~ xzz`: `FBB_FTT_of_squares` at the letters renamed -/
theorem TFF_TBB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri T F F) (tri T B B) :=
  (FBB_FTT_of_squares (F := T) (B := F) (T := B) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    (squares_third carry pullF pullB eTFB meet nest h F)))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `yzz ~ zyx` gives `yyy ~ zxz` -/
theorem cube_of_FBB_BFT (h : K (tri F B B) (tri B F T)) :
    K (tri F F F) (tri B T B) :=
  have h2 : K (tri B F F) (tri F B T) := (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest
    pullF eFTB) T) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eFTB) (Base6.symm meet
    nest pullF eBTF) (Base6.refl meet nest pullF (tri T T (tri T T T))) T) h)
  have h5 : K (tri T B B) (tri B T F) := (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.refl meet nest pullF (tri B B (tri B B B)))
    (Base6.refl meet nest pullF (tri B B (tri B B B))) B) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl
    meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eFBT) B) h)
  (pullF B B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
    meet nest pullF (Base6.n23 carry pullF pullB meet nest B B F F F)) (carry _ _ B F h2)) (Base6.trans meet nest
    pullF (Base6.n23 carry pullF pullB meet nest B F B T F) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
    pullB meet nest B F (Base6.symm meet nest pullF h5)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
    nest B F T B B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B
    F T B B)) (MetaClose.k1 carry pullF pullB meet nest B B (Base6.symm meet nest pullF h))) (Base6.trans meet nest
    pullF (nest F B B B B) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B B B)
    (Base6.exch_of carry pullF pullB meet nest eFBT B))))))

include carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yyy ~ zxz` gives `yzz ~ zyx` -/
theorem FBB_BFT_of_cube (h : K (tri F F F) (tri B T B)) :
    K (tri F B B) (tri B F T) :=
  have h1 : K (tri F F F) (tri T B T) := (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri
    F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) F) (Spine.Six.conj_tri carry pullF pullB meet nest
    (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eTFB) F) h)
  have h4 : K (tri T T T) (tri F B F) := (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest
    pullF eTBF) B) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eFBT) (Base6.refl meet
    nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eFBT) B) (Spine.Six.catalyst carry pullF pullB meet
    nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F)))
    (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) F)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF
    eBFT) (Base6.symm meet nest pullF eTFB) F) h))
  (pullF F F _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
    meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB B)) (Base6.symm meet nest pullF (Base6.n23 carry
    pullF pullB meet nest T F F F B))) (Base6.trans meet nest pullF (carry _ _ T B h1) (Base6.n23 carry pullF pullB
    meet nest T T B T B))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
    meet nest T T (Base6.trans meet nest pullF (Base6.symm meet nest pullF h) h1)) (Base6.symm meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eFTB T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F T T T T)) (Base6.trans meet nest pullF (carry _ _ F T h4) (Base6.n23
    carry pullF pullB meet nest F F B F T))))))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `yzx ~ zyy` gives `yyy ~ zxz`: `cube_of_FBB_BFT` at the letters renamed -/
theorem cube_of_FBT_BFF (h : K (tri F B T) (tri B F F)) :
    K (tri F F F) (tri B T B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eFTB) (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eFTB) T) (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest pullF (tri T T (tri T T T)))
    (Base6.symm meet nest pullF eBTF) T) (cube_of_FBB_BFT (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTFB
    eBFT meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yyy ~ zxz` gives `yzx ~ zyy`: `FBB_BFT_of_cube` at the letters renamed -/
theorem FBT_BFF_of_cube (h : K (tri F F F) (tri B T B)) :
    K (tri F B T) (tri B F F) :=
  (Base6.symm meet nest pullF (FBB_BFT_of_cube (F := B) (B := F) (T := T) carry pullF pullB eBTF eTBF eFBT eTFB eBFT
    meet nest (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest
    (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF) T)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eFTB) (Base6.refl meet nest pullF (tri
    T T (tri T T T))) (Base6.symm meet nest pullF eFTB) T) h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yxz ~ xyy` gives `yyy ~ zxz`: `cube_of_FBB_BFT` at the letters renamed -/
theorem cube_of_FTB_TFF (h : K (tri F T B) (tri T F F)) :
    K (tri F F F) (tri B T B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eFTB) (Base6.symm meet nest pullF eFTB) (Base6.symm meet nest pullF eFTB) T) (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest pullF (tri T T (tri T T T)))
    (Base6.symm meet nest pullF eBTF) T) (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest
    pullF eBFT) F) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F)))
    (Base6.symm meet nest pullF eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) F) (cube_of_FBB_BFT (F := T)
    (B := F) (T := B) carry pullF pullB eFBT eTBF eBFT eTFB meet nest (Base6.symm meet nest pullF h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yyy ~ zxz` gives `yxz ~ xyy`: `FBB_BFT_of_cube` at the letters renamed -/
theorem FTB_TFF_of_cube (h : K (tri F F F) (tri B T B)) :
    K (tri F T B) (tri T F F) :=
  (Base6.symm meet nest pullF (FBB_BFT_of_cube (F := T) (B := F) (T := B) carry pullF pullB eTBF eBTF eFTB eBFT eTFB
    meet nest (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest
    (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF) B)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eFBT) (Base6.refl meet nest pullF (tri
    B B (tri B B B))) (Base6.symm meet nest pullF eFBT) B) (Spine.Six.catalyst carry pullF pullB meet nest
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl
    meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) F) (Spine.Six.conj_tri
    carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) (Base6.symm meet
    nest pullF eTFB) F) h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yxx ~ xyz` gives `yyy ~ zxz`: `cube_of_FBB_BFT` at the letters renamed -/
theorem cube_of_FTT_TFB (h : K (tri F T T) (tri T F B)) :
    K (tri F F F) (tri B T B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet
    nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF
    (tri F F (tri F F F))) F) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eBFT)
    (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) F) (cube_of_FBB_BFT (F := F) (B := T) (T := B)
    carry pullF pullB eTBF eFBT eBTF eFTB meet nest h))

include carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest in
/-- `yyy ~ zxz` gives `yxx ~ xyz`: `FBB_BFT_of_cube` at the letters renamed -/
theorem FTT_TFB_of_cube (h : K (tri F F F) (tri B T B)) :
    K (tri F T T) (tri T F B) :=
  (FBB_BFT_of_cube (F := F) (B := T) (T := B) carry pullF pullB eFBT eBFT eTFB eBTF eFTB meet nest (Spine.Six.catalyst
    carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri F F
    (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F
    F))) F) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest
    pullF eBFT) (Base6.symm meet nest pullF eTFB) F) h))

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `zxy ~ xzz` gives `yyy ~ zxz`: `cube_of_FBB_BFT` at the letters renamed -/
theorem cube_of_BTF_TBB (h : K (tri B T F) (tri T B B)) :
    K (tri F F F) (tri B T B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eFBT) (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eFBT) B) (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eTBF)
    (Base6.refl meet nest pullF (tri B B (tri B B B))) B) (cube_of_FBB_BFT (F := T) (B := B) (T := F) carry pullF
    pullB eBFT eTFB eFBT eTBF meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest in
/-- `yyy ~ zxz` gives `zxy ~ xzz`: `FBB_BFT_of_cube` at the letters renamed -/
theorem BTF_TBB_of_cube (h : K (tri F F F) (tri B T B)) :
    K (tri B T F) (tri T B B) :=
  (Base6.symm meet nest pullF (FBB_BFT_of_cube (F := T) (B := B) (T := F) carry pullF pullB eTFB eFTB eBTF eFBT eTBF
    meet nest (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest
    (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eTBF) B)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm
    meet nest pullF eFBT) (Base6.refl meet nest pullF (tri B B (tri B B B))) B) h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `zxx ~ xzy` gives `yyy ~ zxz`: `cube_of_FBB_BFT` at the letters renamed -/
theorem cube_of_BTT_TBF (h : K (tri B T T) (tri T B F)) :
    K (tri F F F) (tri B T B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eFBT) (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eFBT) B) (Spine.Six.conj_tri carry
    pullF pullB meet nest (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eTBF)
    (Base6.refl meet nest pullF (tri B B (tri B B B))) B) (Spine.Six.catalyst carry pullF pullB meet nest
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF
    eTFB) (Base6.symm meet nest pullF eTFB) F) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest
    pullF eBFT) (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) F)
    (cube_of_FBB_BFT (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFTB eBTF meet nest h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yyy ~ zxz` gives `zxx ~ xzy`: `FBB_BFT_of_cube` at the letters renamed -/
theorem BTT_TBF_of_cube (h : K (tri F F F) (tri B T B)) :
    K (tri B T T) (tri T B F) :=
  (FBB_BFT_of_cube (F := B) (B := T) (T := F) carry pullF pullB eBFT eFBT eTBF eFTB eBTF meet nest (Spine.Six.catalyst
    carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eBTF)
    (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eBTF) T) (Spine.Six.conj_tri carry pullF pullB meet
    nest (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm meet nest pullF eFTB) (Base6.refl meet nest
    pullF (tri T T (tri T T T))) T) (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF
    pullB meet nest (Base6.refl meet nest pullF (tri F F (tri F F F))) (Base6.refl meet nest pullF (tri F F (tri F F
    F))) (Base6.refl meet nest pullF (tri F F (tri F F F))) F) (Spine.Six.conj_tri carry pullF pullB meet nest
    (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eTFB) F) h)))

include carry pullF pullB eBTF eFBT meet nest in
/-- `yzz ~ xyz` gives `yy.w ~ zz.w` -/
theorem squares_of_FBB_TFB (h : K (tri F B B) (tri T F B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (Spine.Six.flip2BF carry pullF pullB meet nest (pullB T B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (nest B B B T B) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
    nest B B B T B) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT B)))) (Base6.trans
    meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B B B)) (Base6.trans meet
    nest pullF (Base6.symm meet nest pullF (nest F B B B B)) (MetaClose.k1 carry pullF pullB meet nest B B
    (Spine.Six.tail2 carry pullF pullB meet nest h B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (nest T F B B B) (Base6.trans meet nest pullF (carry _ _ T B (Spine.Six.tail2 carry pullF pullB meet nest h B))
    (Base6.n23 carry pullF pullB meet nest T T F B B))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest T T (Spine.Six.tail2 carry pullF pullB meet nest h B)) (Base6.symm meet
    nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF B))) (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest B T T T B)) (Base6.symm meet nest pullF (nest B T T T B))))))) w) w))

include carry pullF pullB eTFB meet nest in
/-- `yy.w ~ zz.w` gives `yzz ~ xyz` -/
theorem FBB_TFB_of_squares (h : K (tri F F v) (tri B B v))  :
    K (tri F B B) (tri T F B) :=
  (pullB B B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F B B B B) (Base6.trans meet nest
    pullF (carry _ _ F B (Base6.symm meet nest pullF (Spine.Six.tail2 carry pullF pullB meet nest h B))) (Base6.n23
    carry pullF pullB meet nest F F F B B))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
    meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB B)) (MetaClose.k3 carry pullF pullB meet nest T F
    (Spine.Six.tail2 carry pullF pullB meet nest h B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest T F B B B)) (Base6.symm meet nest pullF (nest T F B B B))))))

include carry pullF pullB eBTF eTFB eFBT meet nest in
/-- `yzx ~ zxx` gives `yy.w ~ zz.w`: `squares_of_FBB_TFB` at the letters renamed -/
theorem squares_of_FBT_BTT (h : K (tri F B T) (tri B T T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (squares_of_FBB_TFB (F := B) (B := T) (T := F) carry pullF pullB eTFB eBTF meet nest (Base6.symm meet nest pullF
    h) F) w))

include carry pullF pullB eTBF eFBT meet nest in
/-- `yy.w ~ zz.w` gives `yzx ~ zxx`: `FBB_TFB_of_squares` at the letters renamed -/
theorem FBT_BTT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F B T) (tri B T T) :=
  (Base6.symm meet nest pullF (FBB_TFB_of_squares (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest
    (squares_third (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF h) F)))

include carry pullF pullB eBFT eTBF eFBT meet nest in
/-- `yxz ~ xzz` gives `yy.w ~ zz.w`: `squares_of_FBB_TFB` at the letters renamed -/
theorem squares_of_FTB_TBB (h : K (tri F T B) (tri T B B)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_third (F := B) (B := T) (T := F) carry pullF pullB eFBT meet nest (Base6.symm
    meet nest pullF (squares_of_FBB_TFB (F := T) (B := B) (T := F) carry pullF pullB eBFT eTBF meet nest (Base6.symm
    meet nest pullF h) F)) w))

include carry pullF pullB eFTB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `yxz ~ xzz`: `FBB_TFB_of_squares` at the letters renamed -/
theorem FTB_TBB_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F T B) (tri T B B) :=
  (Base6.symm meet nest pullF (FBB_TFB_of_squares (F := T) (B := B) (T := F) carry pullF pullB eFTB meet nest
    (Base6.symm meet nest pullF (squares_third (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm
    meet nest pullF h) F))))

include carry pullF pullB eFTB eBFT eTBF meet nest in
/-- `yxx ~ zyx` gives `yy.w ~ zz.w`: `squares_of_FBB_TFB` at the letters renamed -/
theorem squares_of_FTT_BFT (h : K (tri F T T) (tri B F T)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (squares_of_FBB_TFB (F := F) (B := T) (T
    := B) carry pullF pullB eTBF eFTB meet nest h F) w)

include carry pullF pullB eTFB eBFT meet nest in
/-- `yy.w ~ zz.w` gives `yxx ~ zyx`: `FBB_TFB_of_squares` at the letters renamed -/
theorem FTT_BFT_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri F T T) (tri B F T) :=
  (FBB_TFB_of_squares (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (squares_third carry pullF pullB
    eTFB meet nest h F))

include carry pullF pullB eFTB eBFT meet nest in
/-- `zyy ~ xzy` gives `yy.w ~ zz.w`: `squares_of_FBB_TFB` at the letters renamed -/
theorem squares_of_BFF_TBF (h : K (tri B F F) (tri T B F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (Base6.symm meet nest pullF (squares_of_FBB_TFB (F := B) (B := F) (T := T) carry pullF pullB eFTB eBFT meet nest h
    w))

include carry pullF pullB eTBF meet nest in
/-- `yy.w ~ zz.w` gives `zyy ~ xzy`: `FBB_TFB_of_squares` at the letters renamed -/
theorem BFF_TBF_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B F F) (tri T B F) :=
  (FBB_TFB_of_squares (F := B) (B := F) (T := T) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eTFB eBFT eFBT meet nest in
/-- `zxy ~ xyy` gives `yy.w ~ zz.w`: `squares_of_FBB_TFB` at the letters renamed -/
theorem squares_of_BTF_TFF (h : K (tri B T F) (tri T F F)) (w : Word) :
    K (tri F F w) (tri B B w) :=
  (squares_third (F := F) (B := T) (T := B) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    (squares_of_FBB_TFB (F := T) (B := F) (T := B) carry pullF pullB eFBT eTFB meet nest (Base6.symm meet nest pullF
    h) F)) w)

include carry pullF pullB eBTF eTFB meet nest in
/-- `yy.w ~ zz.w` gives `zxy ~ xyy`: `FBB_TFB_of_squares` at the letters renamed -/
theorem BTF_TFF_of_squares (h : K (tri F F v) (tri B B v)) :
    K (tri B T F) (tri T F F) :=
  (Base6.symm meet nest pullF (FBB_TFB_of_squares (F := T) (B := F) (T := B) carry pullF pullB eBTF meet nest
    (Base6.symm meet nest pullF (squares_third carry pullF pullB eTFB meet nest h F))))

include carry pullF pullB eTFB eBFT meet nest in
/-- `yxz ~ zxy` gives `yzx ~ xzy`, the letters carried by cubes -/
theorem turned_of_FTB_BTF (h : K (tri F T B) (tri B T F)) :
    K (tri F B T) (tri T B F) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet
    nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF eTFB) F)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF
    eBFT) (Base6.refl meet nest pullF (tri F F (tri F F F))) F) h)

include carry pullF pullB eTFB eBFT meet nest in
/-- `yzx ~ xzy` gives `yxz ~ zxy`, the letters carried by cubes -/
theorem FTB_BTF_of_turned (h : K (tri F B T) (tri T B F)) :
    K (tri F T B) (tri B T F) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet
    nest pullF (tri F F (tri F F F))) (Base6.symm meet nest pullF eTFB) (Base6.symm meet nest pullF eBFT) F)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eBFT) (Base6.symm meet nest pullF
    eTFB) (Base6.refl meet nest pullF (tri F F (tri F F F))) F) h)

include carry pullF pullB eBTF eFTB meet nest in
/-- `zyx ~ xyz` gives `yzx ~ xzy`, the letters carried by cubes -/
theorem turned_of_BFT_TFB (h : K (tri B F T) (tri T F B)) :
    K (tri F B T) (tri T B F) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eFTB) (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest pullF (tri T T (tri T T T))) T)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm
    meet nest pullF eBTF) (Base6.symm meet nest pullF eFTB) T) h)

include carry pullF pullB eBTF eFTB meet nest in
/-- `yzx ~ xzy` gives `zyx ~ xyz`, the letters carried by cubes -/
theorem BFT_TFB_of_turned (h : K (tri F B T) (tri T B F)) :
    K (tri B F T) (tri T F B) :=
  (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
    nest pullF eBTF) (Base6.symm meet nest pullF eFTB) (Base6.refl meet nest pullF (tri T T (tri T T T))) T)
    (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm
    meet nest pullF eFTB) (Base6.symm meet nest pullF eBTF) T) h)

end Lines
end ClosingPairs
end Tristar3
