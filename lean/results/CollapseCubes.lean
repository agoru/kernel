module

prelude
public import Base6
public import SpineSix
public import SpineTurns
public import CollapseForms

/-! The collapse forms of nine pairs of words in the cubes of the letters: the pairs within `x^9`, `y^9`, `z^9`, within
`x^6`, `x^3 y^3`, `y^3 x^3`, and within `x^12` and the squares of the two turns `x^3 y^3` and `y^3 x^3`. The symmetric
group on three letters ties the two words of each. The words of six and of twelve letters are taken in front of one
word or behind one word. Each theorem brings its premise, by turns and laps, to the tie of two cubes `a^3 ~ b^3` in one
context, takes the context off by the cancellations, and ends at the collapse form of `aaa ~ bbb` (`CollapseForms`). -/

@[expose] public section

namespace Tristar3
namespace CollapseCubes

section Lines
variable {Word : Type} {tri : Word → Word → Word → Word} {F B T w : Word} {K : Word → Word → Prop}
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

include carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest in
/-- `xxx.xxx.xxx ~ yyy.yyy.yyy` ties `x` and `y`: it gives `xxx ~ yyy` -/
theorem cubes_TTT_FFF (h : K (tri (tri T T T) (tri T T T) (tri T T T)) (tri (tri F F F) (tri F F F) (tri F F F))) :
    K T F :=
  (Collapse.Six.col3_TTT_FFF carry pullF pullB eFTB eTFB eBFT meet nest (pullF T (tri T T (tri T T T)) _ _
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (nest T T T (tri T T T) (tri T T T))) h) (Base6.trans meet nest pullF (nest F F F (tri F F F) (tri F F F))
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri F F (tri F F F)) F F F)))) (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F (tri F F (tri F F F)) F F F))
    (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest
    F F F (tri F F F) F) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.n23 carry
    pullF pullB meet nest F F F F F)) (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT F)))))
    (Base6.trans meet nest pullF (nest T T (tri T T (tri T T F)) F F) (Base6.trans meet nest pullF (carry _ _ T F
    (Base6.trans meet nest pullF (carry _ _ T F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T
    T T F))) (Base6.symm meet nest pullF (nest T T (tri T T T) F F)))) (Base6.n23 carry pullF pullB meet nest T (tri T
    T (tri T T T)) F F F)))))))

include carry pullF pullB eFTB eBFT eFBT meet nest in
/-- `xxx.xxx.xxx ~ zzz.zzz.zzz` ties `x` and `y`: it gives `xxx ~ zzz` -/
theorem cubes_TTT_BBB (h : K (tri (tri T T T) (tri T T T) (tri T T T)) (tri (tri B B B) (tri B B B) (tri B B B))) :
    K T F :=
  (Collapse.Six.col3_TTT_BBB carry pullF pullB eFBT meet nest (pullF T (tri T T (tri T T T)) _ _
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (nest T T T (tri T T T) (tri T T T))) h) (Base6.trans meet nest pullF (nest B B B (tri B B B) (tri B B B))
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri B B (tri B B B)) B B B)))) (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B (tri B B (tri B B B)) B B B))
    (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest
    B B B (tri B B B) B) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (Base6.n23 carry
    pullF pullB meet nest B B B B B)) (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT B)))))
    (Base6.trans meet nest pullF (nest T T (tri T T (tri T T B)) B B) (Base6.trans meet nest pullF (carry _ _ T B
    (Base6.trans meet nest pullF (carry _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T
    T T B))) (Base6.symm meet nest pullF (nest T T (tri T T T) B B)))) (Base6.n23 carry pullF pullB meet nest T (tri T
    T (tri T T T)) B B B)))))))

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `yyy.yyy.yyy ~ zzz.zzz.zzz` ties `x` and `y`: it gives `yyy ~ zzz` -/
theorem cubes_FFF_BBB (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri B B B) (tri B B B) (tri B B B))) :
    K T F :=
  (Collapse.Six.col3_FFF_BBB carry pullF pullB eBFT eTBF eFBT meet nest (pullF F (tri F F (tri F F F)) _ _
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (nest F F F (tri F F F) (tri F F F))) h) (Base6.trans meet nest pullF (nest B B B (tri B B B) (tri B B B))
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri B B (tri B B B)) B B B)))) (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B (tri B B (tri B B B)) B B B))
    (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23
    carry pullF pullB meet nest B B B (tri B B B) B) (MetaClose.k3 carry pullF pullB meet nest B B (Base6.n23 carry
    pullF pullB meet nest B B B B B))) (Base6.trans meet nest pullF (Spine.Centre.lapB carry pullF pullB meet nest
    eFTB eBFT eFBT B) (Base6.symm meet nest pullF (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT
    B)))))) (Base6.trans meet nest pullF (nest F F (tri F F (tri F F B)) B B) (Base6.trans meet nest pullF (carry _ _
    F B (Base6.trans meet nest pullF (carry _ _ F B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
    F F F F B))) (Base6.symm meet nest pullF (nest F F (tri F F F) B B)))) (Base6.n23 carry pullF pullB meet nest F
    (tri F F (tri F F F)) B B B)))))))

include carry pullF pullB eFTB eTFB eBFT meet nest in
/-- `xxx.xxx.w ~ xxx.yyy.w` ties `x` and `y`: it gives `xxx ~ yyy` -/
theorem cubes_TT_TF (h : K (tri (tri T T T) (tri T T T) w) (tri (tri T T T) (tri F F F) w)) :
    K T F :=
  (Collapse.Six.col3_TTT_FFF carry pullF pullB eFTB eTFB eBFT meet nest (Spine.Six.midpull carry pullF pullB meet nest
    h))

include carry pullF pullB eFTB eTFB eBFT meet nest in
/-- and `w.xxx.xxx ~ w.xxx.yyy`, the word in front -/
theorem cubes_TT_TF_behind (h : K (tri w (tri T T T) (tri T T T)) (tri w (tri T T T) (tri F F F))) :
    K T F :=
  (cubes_TT_TF carry pullF pullB eFTB eTFB eBFT meet nest (Spine.Six.flip2BF carry pullF pullB meet nest h w))

include carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest in
/-- `xxx.xxx.w ~ yyy.xxx.w` ties `x` and `y`: it gives `yyy ~ xxx` -/
theorem cubes_TT_FT (h : K (tri (tri T T T) (tri T T T) w) (tri (tri F F F) (tri T T T) w)) :
    K T F :=
  (Collapse.Six.col3_TTT_FFF carry pullF pullB eFTB eTFB eBFT meet nest (Base6.symm meet nest pullF (Spine.Six.midpull
    carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (nest F F F (tri F F F) w) (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) w)) (Base6.trans meet nest
    pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.n23 carry pullF pullB meet nest F F F F w))
    (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT w))) (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T T (tri T T w))) (Base6.symm
    meet nest pullF (nest T T T T (tri T T w)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
    carry pullF pullB meet nest (tri T T T) T T T w)) h))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest in
/-- and `w.xxx.xxx ~ w.yyy.xxx`, the word in front -/
theorem cubes_TT_FT_behind (h : K (tri w (tri T T T) (tri T T T)) (tri w (tri F F F) (tri T T T))) :
    K T F :=
  (cubes_TT_FT carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest (Spine.Six.flip2BF carry pullF pullB meet nest h
    w))

include carry pullF pullB eFTB eBFT eTBF eFBT meet nest in
/-- `xxx.yyy.w ~ yyy.xxx.w` ties `x` and `y`: it gives `yyy ~ zzz` -/
theorem cubes_TF_FT (h : K (tri (tri T T T) (tri F F F) w) (tri (tri F F F) (tri T T T) w)) :
    K T F :=
  (Collapse.Six.col3_FFF_BBB carry pullF pullB eBFT eTBF eFBT meet nest (Spine.Six.midpull carry pullF pullB meet nest
    (Base6.trans meet nest pullF h (Spine.Centre.turn_TB carry pullF pullB meet nest eFTB w))))

include carry pullF pullB eFTB eBFT eTBF eFBT meet nest in
/-- and `w.xxx.yyy ~ w.yyy.xxx`, the word in front -/
theorem cubes_TF_FT_behind (h : K (tri w (tri T T T) (tri F F F)) (tri w (tri F F F) (tri T T T))) :
    K T F :=
  (cubes_TF_FT carry pullF pullB eFTB eBFT eTBF eFBT meet nest (Spine.Six.flip2BF carry pullF pullB meet nest h w))

include carry pullF pullB eFTB eBFT eTBF eFBT meet nest in
/-- `xxx.xxx.xxx.xxx.w ~ xxx.yyy.xxx.yyy.w` ties `x` and `y`: it gives `zzz ~ yyy` -/
theorem cubes_TTTT_TFTF (h : K (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) w)) (tri (tri T T T) (tri F F
  F) (tri (tri T T T) (tri F F F) w))) :
    K T F :=
  (Collapse.Six.col3_FFF_BBB carry pullF pullB eBFT eTBF eFBT meet nest (Base6.symm meet nest pullF (Spine.Six.midpull
    carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (nest (tri T T T) T (tri T T (tri B B B)) (tri B B B) w) (carry _ _ (tri T T T) w (Base6.symm meet nest pullF
    (nest T T T (tri B B B) (tri B B B))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T
    T T) (tri T T T) (tri B B B) (tri B B B) w) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest
    (tri T T T) (tri T T T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest B B B (tri B B B) w)
    (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B B) w) (MetaClose.k3 carry pullF
    pullB meet nest B B (Base6.n23 carry pullF pullB meet nest B B B B w)))) (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT w) (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest T T T T (tri T T w)))) (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (nest T T T T (tri T T w))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T T T) T
    T T w)))))) h))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet
    nest (tri T T T) (tri F F F) (Base6.n23 carry pullF pullB meet nest (tri T T T) F F F w)) (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T T T) (tri F F F) (tri T T T) F
    (tri F F w))) (carry _ _ (tri T T T) (tri F F w) (Spine.Centre.turn_TB carry pullF pullB meet nest eFTB F))))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri T T T) (tri T T T) (tri B B B) F (tri F F w)))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri (tri T T T)
    (tri T T T) (tri B B B)) F F F w)) (MetaClose.k1 carry pullF pullB meet nest (tri F F F) w (Base6.n23 carry pullF
    pullB meet nest (tri T T T) T T T (tri B B B))))))))))

include carry pullF pullB eFTB eBFT eTBF eFBT meet nest in
/-- and `w.xxx.xxx.xxx.xxx ~ w.xxx.yyy.xxx.yyy`, the word in front -/
theorem cubes_TTTT_TFTF_behind (h : K (tri (tri w (tri T T T) (tri T T T)) (tri T T T) (tri T T T)) (tri (tri w (tri T
  T T) (tri F F F)) (tri T T T) (tri F F F))) :
    K T F :=
  (cubes_TTTT_TFTF carry pullF pullB eFTB eBFT eTBF eFBT meet nest (Spine.Six.flip4BF carry pullF pullB meet nest h
    w))

include carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest in
/-- `xxx.xxx.xxx.xxx.w ~ yyy.xxx.yyy.xxx.w` ties `x` and `y`: it gives `zzz ~ xxx` -/
theorem cubes_TTTT_FTFT (h : K (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) w)) (tri (tri F F F) (tri T T
  T) (tri (tri F F F) (tri T T T) w))) :
    K T F :=
  (Collapse.Six.col3_TTT_BBB carry pullF pullB eFBT meet nest (Base6.symm meet nest pullF (Spine.Six.midpull
    carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (nest (tri T T T) T (tri T T (tri B B B)) (tri B B B) w) (carry _ _ (tri T T T) w
    (Base6.symm meet nest pullF (nest T T T (tri B B B) (tri B B B))))) (Base6.trans meet nest pullF (Base6.n23 carry
    pullF pullB meet nest (tri T T T) (tri T T T) (tri B B B) (tri B B B) w) (MetaClose.k3 carry pullF pullB meet nest
    (tri T T T) (tri T T T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest B B B (tri B B B) w)
    (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B B) w) (MetaClose.k3 carry pullF
    pullB meet nest B B (Base6.n23 carry pullF pullB meet nest B B B B w)))) (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT w) (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest T T T T (tri T T w)))) (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (nest T T T T (tri T T w))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T T T) T
    T T w)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF h (MetaClose.k3 carry pullF pullB meet
    nest (tri F F F) (tri T T T) (Base6.n23 carry pullF pullB meet nest (tri F F F) T T T w))) (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F F F) (tri T T T) (tri F F F) T
    (tri T T w))) (carry _ _ (tri F F F) (tri T T w) (Spine.Centre.turn_FB carry pullF pullB meet nest eTFB T)))))
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F F F (tri (tri F F
    F) (tri B B B) T) (tri T T w)) (carry _ _ F (tri T T w) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
    pullB meet nest F F (Base6.n23 carry pullF pullB meet nest (tri F F F) B B B T)) (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F F (tri F F F) B (tri B B T)))))) (Base6.trans meet nest pullF (Base6.symm
    meet nest pullF (nest F F (tri F (tri F F F) B) (tri B B T) (tri T T w))) (MetaClose.k1 carry pullF pullB meet
    nest (tri B B T) (tri T T w) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.n23
    carry pullF pullB meet nest F F F F B)) (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT B)))))
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T T (tri T T (tri T T B)) (tri B B T) (tri T T w))
    (carry _ _ T (tri T T w) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T T T (tri T T B) (tri B B
    T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri T T T) T T B (tri B B T))) (Base6.symm
    meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri (tri T T T) T T) B B B T)))))) (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF (nest T (tri (tri T T T) T T) (tri B B B) T (tri T T w))) (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T (tri (tri T T T) T T) (tri B B B))
    T T T w)) (MetaClose.k1 carry pullF pullB meet nest (tri T T T) w (Base6.trans meet nest pullF (Base6.n23 carry
    pullF pullB meet nest T (tri T T T) T T (tri B B B)) (Base6.symm meet nest pullF (nest T T T T (tri T T (tri B B
    B))))))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest in
/-- and `w.xxx.xxx.xxx.xxx ~ w.yyy.xxx.yyy.xxx`, the word in front -/
theorem cubes_TTTT_FTFT_behind (h : K (tri (tri w (tri T T T) (tri T T T)) (tri T T T) (tri T T T)) (tri (tri w (tri F
  F F) (tri T T T)) (tri F F F) (tri T T T))) :
    K T F :=
  (cubes_TTTT_FTFT carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest (Spine.Six.flip4BF carry pullF pullB meet
    nest h w))

include carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest in
/-- `xxx.yyy.xxx.yyy.w ~ yyy.xxx.yyy.xxx.w` ties `x` and `y`: it gives `yyy ~ xxx` -/
theorem cubes_TFTF_FTFT (h : K (tri (tri T T T) (tri F F F) (tri (tri T T T) (tri F F F) w)) (tri (tri F F F) (tri T T
  T) (tri (tri F F F) (tri T T T) w))) :
    K T F :=
  (Collapse.Six.col3_TTT_FFF carry pullF pullB eFTB eTFB eBFT meet nest (Base6.symm meet nest pullF (Spine.Six.midpull
    carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri (tri T T T) T (tri T T (tri B B B))) F F F w))
    (MetaClose.k1 carry pullF pullB meet nest F w (Base6.trans meet nest pullF (nest (tri T T T) T (tri T T (tri B B
    B)) F F) (carry _ _ (tri T T T) F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T T T (tri B B B)
    F)) (Base6.symm meet nest pullF (Spine.Centre.turn_TB carry pullF pullB meet nest eFTB F))))))) (Base6.trans meet
    nest pullF (nest (tri T T T) (tri (tri F F F) (tri T T T) F) F F w) (Base6.n23 carry pullF pullB meet nest (tri T
    T T) (tri (tri F F F) (tri T T T) F) F F w))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23
    carry pullF pullB meet nest (tri T T T) (tri F F F) (tri T T T) F (tri F F w)) (MetaClose.k3 carry pullF pullB
    meet nest (tri T T T) (tri F F F) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T T T) F
    F F w)))) (Base6.trans meet nest pullF h (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest
    (tri F F F) (tri T T T) (Base6.n23 carry pullF pullB meet nest (tri F F F) T T T w)) (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest (tri F F F) (tri T T T) (tri F F F) T (tri T T w))))))) (Base6.trans meet
    nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ (tri F F F) (tri T T w)
    (Spine.Centre.turn_FB carry pullF pullB meet nest eTFB T)) (nest F F F (tri (tri F F F) (tri B B B) T) (tri T T
    w))) (Base6.trans meet nest pullF (carry _ _ F (tri T T w) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
    pullB meet nest F F (Base6.n23 carry pullF pullB meet nest (tri F F F) B B B T)) (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F F (tri F F F) B (tri B B T))))) (Base6.trans meet nest pullF (Base6.symm
    meet nest pullF (nest F F (tri F (tri F F F) B) (tri B B T) (tri T T w))) (MetaClose.k1 carry pullF pullB meet
    nest (tri B B T) (tri T T w) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.n23
    carry pullF pullB meet nest F F F F B)) (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT B))))))
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T T (tri T T (tri T T B)) (tri B B T) (tri T T w))
    (carry _ _ T (tri T T w) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T T T (tri T T B) (tri B B
    T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri T T T) T T B (tri B B T))) (Base6.symm
    meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri (tri T T T) T T) B B B T)))))) (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF (nest T (tri (tri T T T) T T) (tri B B B) T (tri T T w))) (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T (tri (tri T T T) T T) (tri B B B))
    T T T w)) (MetaClose.k1 carry pullF pullB meet nest (tri T T T) w (Base6.trans meet nest pullF (Base6.n23 carry
    pullF pullB meet nest T (tri T T T) T T (tri B B B)) (Base6.symm meet nest pullF (nest T T T T (tri T T (tri B B
    B))))))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest in
/-- and `w.xxx.yyy.xxx.yyy ~ w.yyy.xxx.yyy.xxx`, the word in front -/
theorem cubes_TFTF_FTFT_behind (h : K (tri (tri w (tri T T T) (tri F F F)) (tri T T T) (tri F F F)) (tri (tri w (tri F
  F F) (tri T T T)) (tri F F F) (tri T T T))) :
    K T F :=
  (cubes_TFTF_FTFT carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest (Spine.Six.flip4BF carry pullF pullB meet nest
    h w))

end Lines
end CollapseCubes
end Tristar3
