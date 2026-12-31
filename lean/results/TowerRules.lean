module

prelude
public import Base6
public import ENative
public import SpineSix
public import MetaClose
public import ClosingPairs

/-! The congruences of the tower of quotient graphs, each from the next, and three rules at the cubes of words of length
five. The letters `T`, `F`, `B` are the `x`, `y`, `z` of the comments. The congruences are

- (P18) `xx.xxxyyy.w ~ xxxyyy.xx.w`,
- (P54) `xx.yy.zz.w ~ xxxxxx.w`,
- (P162) `xxxyyy.xx.xxxyyy.xxxx.w ~ xx.xxxyyy.xxxx.xxxyyy.w`,
- (G*) `xx.yy.w ~ yy.xx.w`.

(P18) gives (P54) (`p54_of_p18`), and (P54) gives (P162) and (G*) (`p162_of_p54`, `pdual_of_p54`). Each is also given
by a short tie and gives it back: (P18) by `yx.w ~ xz.w` and by `xx.w ~ yy.w`, (P54) by `xyx ~ zzz`, (P162) by
`xxyxx ~ yyyyy`, (G*) by `xyx ~ yxy`. The rules `level_*` take the tie of two words of five letters with every letter
read as its cube, and give a tie of two cubes.

Each theorem is a derivation over the eleven lines, its premise a hypothesis of that theorem alone, so each is a derived
rule. It is a chain of clauses (`a.bbb ~ bbb.c`, each letter passing the cube of another), nestings and the premise, in
a context that the cancellations take off. A premise in front of a word is taken in front of one word, `v`, and used in
front of any. -/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Tristar3
namespace TowerRules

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

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `xx.w ~ yy.w` gives (P18): in `xxx.xx.yyy.w` the second pair of letters becomes `yy`, and the last pair of `yyyyy`
becomes `xx` -/
theorem p18_of_squares (v w : Word) (h1 : K (tri T T v) (tri F F v)) :
    K (tri T T (tri T T (tri T F (tri F F w)))) (tri T T (tri T F (tri F F (tri T T w)))) :=
  (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
    meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F (tri F F w))) (carry _ _ T (tri F F w)
    (Spine.Six.tail2 carry pullF pullB meet nest h1 F))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
    meet nest T (tri F F F) (Base6.symm meet nest pullF (Spine.Six.tail2 carry pullF pullB meet nest h1 w)))
    (Base6.n23 carry pullF pullB meet nest T F F F (tri T T w)))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- (P18) gives `xx.w ~ yy.w`: in front of `xxxyyy.v`, `yy` passes the two cubes as `xx`, four clauses, and (P18)
brings it back as `xx` -/
theorem squares_of_p18 (v w : Word) (h1 : K (tri T T (tri T T (tri T F (tri F F v)))) (tri T T (tri T F (tri F F (tri
  T T v))))) :
    K (tri T T w) (tri F F w) :=
  (Spine.Six.tail2 carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F T T (tri T F (tri F F
    v)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F F
    T) T T F (tri F F v))) (MetaClose.k1 carry pullF pullB meet nest F (tri F F v) (Base6.trans meet nest pullF
    (Spine.Six.flip4FB carry pullF pullB meet nest eFTB F) (Base6.trans meet nest pullF (Base6.glue_of carry pullF
    pullB meet nest F T T T B) (Base6.exch_of carry pullF pullB meet nest eFTB B)))))) (Base6.trans meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest T T (tri T B B) F (tri F F v)) (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T B
    B F (tri F F v)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri B B F) F F v)))
    (Base6.trans meet nest pullF (carry _ _ T v (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet
    nest eBFT B) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B F F F T) (Base6.exch_of
    carry pullF pullB meet nest eBFT T)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F
    (tri F T T) v) (MetaClose.k3 carry pullF pullB meet nest T F (Base6.n23 carry pullF pullB meet nest F F T T
    v)))))) (Base6.symm meet nest pullF h1))))) w)

include carry pullF pullB eBFT eTBF meet nest in
/-- `yx.v ~ xz.v` gives `xx.w ~ yy.w`: in front of them `yyy.x`, four clauses, and the premise three times -/
theorem squares_of_pass (h : K (tri F T v) (tri T B v)) (w : Word) :
    K (tri T T w) (tri F F w) :=
  (pullF F (tri F F T) _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest F (tri F F T) T T w)) (Base6.trans meet nest pullF (MetaClose.k1 carry
    pullF pullB meet nest T w (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T T)
    (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT T)))) (nest B F (tri F F T) T w)))
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ B w (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T T) (Base6.symm meet nest pullF (Base6.exch_of carry
    pullF pullB meet nest eBFT T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry
    pullF pullB meet nest B F F F T)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB
    carry pullF pullB meet nest eBFT B)) (nest B B F F F))))) (Base6.symm meet nest pullF (nest B B (tri B F F) F w)))
    (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F w (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF F))
    (Base6.symm meet nest pullF (Spine.Six.tail2 carry pullF pullB meet nest h (tri B B F)))) (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T B B F)) (carry _ _ F F (Base6.trans
    meet nest pullF (Base6.symm meet nest pullF (Spine.Six.tail2 carry pullF pullB meet nest h B)) (Base6.symm meet
    nest pullF (Spine.Six.flip2FB carry pullF pullB meet nest h F))))))) (Base6.glue_of carry pullF pullB meet nest F
    (tri F F T) F F w)))))

include carry pullF pullB eFTB meet nest in
/-- `xx.v ~ yy.v` gives `yx.w ~ xz.w`: `yy.yx ~ y.xxx ~ xxx.z ~ yy.xz` in front of `w`, the premise twice and one
clause -/
theorem pass_of_squares (h : K (tri T T v) (tri F F v)) (w : Word) :
    K (tri F T w) (tri T B w) :=
  (pullF F F _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
    carry pullF pullB meet nest F F F T w)) (carry _ _ F w (Base6.symm meet nest pullF (Spine.Six.tail2 carry pullF
    pullB meet nest h T)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F T T T w)
    (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB w) (Spine.Six.tail2 carry pullF pullB
    meet nest h (tri T B w))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `yx.v ~ xz.v` gives (P18), by the squares -/
theorem p18_of_pass (v w : Word) (h1 : K (tri F T v) (tri T B v)) :
    K (tri T T (tri T T (tri T F (tri F F w)))) (tri T T (tri T F (tri F F (tri T T w)))) :=
  (p18_of_squares carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest v w (squares_of_pass carry pullF pullB
    eBFT eTBF meet nest h1 v))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- (P18) gives `yx.w ~ xz.w`, by the squares -/
theorem pass_of_p18 (v w : Word) (h1 : K (tri T T (tri T T (tri T F (tri F F v)))) (tri T T (tri T F (tri F F (tri T T
  v))))) :
    K (tri F T w) (tri T B w) :=
  (pass_of_squares carry pullF pullB eFTB meet nest (squares_of_p18 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest v v h1) w)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- (P18) gives (P54): it ties `xx` to `yy` (`squares_of_p18`), and the cube of `x` carries that tie to one of `xx`
and `zz`; in `xx.yy.zz.w` the second and the third square become `xx` -/
theorem p54_of_p18 (v w : Word) (h1 : K (tri T T (tri T T (tri T F (tri F F v)))) (tri T T (tri T F (tri F F (tri T T
  v))))) :
    K (tri T T (tri F F (tri B B w))) (tri T T (tri T T (tri T T w))) :=
  (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Spine.Six.tail2 carry pullF pullB meet nest (squares_of_p18 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
    nest v v h1) (tri B B w))) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.symm meet nest pullF
    (ClosingPairs.squares_third (F := T) (B := F) (T := B) carry pullF pullB eBTF meet nest (squares_of_p18 carry
    pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest v v h1) w)))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- (P54) gives (G*): between `yyyzz` in front and `y` behind, the premise twice, as `yyzz ~ xxxx`, and six clauses -/
theorem pdual_of_p54 (v w : Word) (h1 : K (tri T T (tri F F (tri B B v))) (tri T T (tri T T (tri T T v)))) :
    K (tri T T (tri F F w)) (tri F F (tri T T w)) :=
  (Spine.Six.flip4BF carry pullF pullB meet nest (pullB F w _ _ (MetaClose.k1 carry pullF pullB meet nest F w
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri F F (tri F B B))
    T T F F) (MetaClose.k1 carry pullF pullB meet nest (tri T T F) F (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F B B)) (Spine.Six.flip4FB
    carry pullF pullB meet nest (pullF T T _ _ h1) F)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB
    meet nest F T T T T) (Base6.exch_of carry pullF pullB meet nest eFTB T))))) (Base6.trans meet nest pullF (nest T T
    (tri T B T) (tri T T F) F) (Base6.trans meet nest pullF (carry _ _ T F (Base6.trans meet nest pullF (Base6.symm
    meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri T B T) T T F)) (Base6.trans meet nest pullF (carry _
    _ T F (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBTF T) (Base6.trans meet nest
    pullF (Base6.glue_of carry pullF pullB meet nest T T T T F) (Base6.symm meet nest pullF (Spine.Six.tail4 carry
    pullF pullB meet nest (pullF T T _ _ h1) F))))) (Base6.symm meet nest pullF (nest T F F (tri B B F) F)))))
    (Base6.n23 carry pullF pullB meet nest T (tri T F F) (tri B B F) F F)))) (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T (tri T F F) (Base6.trans meet nest pullF
    (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B) (Base6.trans meet nest pullF (Base6.glue_of carry pullF
    pullB meet nest B F F F T) (Base6.exch_of carry pullF pullB meet nest eBFT T)))) (Base6.symm meet nest pullF (nest
    T T F F (tri F F (tri F T T))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry
    pullF pullB meet nest (tri T T F) F F F (tri F T T))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB
    meet nest F (tri F T T) (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB T)
    (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F F F B) (Base6.exch_of carry pullF
    pullB meet nest eTFB B)))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F F (tri F
    B B)) F F T T)))))))) w)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- (P54) gives (P162): the last `xxxx` becomes `yyzz`, by (P54), and `xxyy` becomes `yyxx`, by (G*); the other steps
are six clauses -/
theorem p162_of_p54 (v w : Word) (h1 : K (tri T T (tri F F (tri B B v))) (tri T T (tri T T (tri T T v)))) :
    K (tri T T (tri T F (tri F F (tri T T (tri T T (tri T F (tri F F (tri T T (tri T T w))))))))) (tri T T (tri T T
      (tri T F (tri F F (tri T T (tri T T (tri T T (tri T F (tri F F w))))))))) :=
  (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T F (MetaClose.k3 carry pullF pullB meet nest F F
    (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest T F (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet
    nest F F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.tail4 carry pullF pullB meet nest
    (pullF T T _ _ h1) w)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B B w))))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F B B)
    w)) (carry _ _ F w (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
    nest eTFB B)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest
    T F F F B)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB T)))))))) (Base6.symm
    meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F (tri (tri T T F) F F) w)))) (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest T T T (tri F F (tri (tri T T F) F F)) w))) (Base6.trans meet nest
    pullF (carry _ _ T w (Spine.Six.tail4 carry pullF pullB meet nest (pdual_of_p54 carry pullF pullB eBTF eFTB eTFB
    eBFT eTBF eFBT meet nest v T h1) (tri (tri T T F) F F))) (Base6.n23 carry pullF pullB meet nest T F F (tri T T
    (tri (tri T T F) F F)) w)))) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF (tri F
    (tri T T (tri (tri T T F) F F)) w)))))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F
    F F (tri B T (tri T T (tri F (tri T T (tri (tri T T F) F F)) w)))))) (Base6.trans meet nest pullF (Base6.symm meet
    nest pullF (Base6.glue_of carry pullF pullB meet nest (tri T F F) F B T (tri T T (tri F (tri T T (tri (tri T T F)
    F F)) w)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T (tri T T (tri F (tri T T (tri
    (tri T T F) F F)) w)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB T)))
    (MetaClose.k3 carry pullF pullB meet nest (tri (tri T T F) F F) T (Base6.symm meet nest pullF (Base6.n23 carry
    pullF pullB meet nest T T F (tri T T (tri (tri T T F) F F)) w)))))) (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri (tri T T F) F F) T T (tri T F
    (tri T T (tri (tri T T F) F F))) w)) (Base6.trans meet nest pullF (carry _ _ (tri (tri T T F) F F) w (Base6.symm
    meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF (tri T T (tri (tri T T F) F F))))) (Base6.n23
    carry pullF pullB meet nest (tri (tri T T F) F F) B T (tri T T (tri T T (tri (tri T T F) F F))) w))) (Base6.trans
    meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri T T F) F F B (tri T (tri T T (tri T T (tri (tri T
    T F) F F))) w)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T F F (tri F B (tri T
    (tri T T (tri T T (tri (tri T T F) F F))) w))) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet
    nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB (tri T (tri T T (tri T T
    (tri (tri T T F) F F))) w))) (MetaClose.k3 carry pullF pullB meet nest T F (MetaClose.k3 carry pullF pullB meet
    nest F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri T T (tri (tri T T F) F F))
    w) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
    nest T T T (tri (tri T T F) F F) w) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF
    (Base6.n23 carry pullF pullB meet nest T (tri T T F) F F w) (Base6.n23 carry pullF pullB meet nest T T T F (tri F
    F w))))))))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `xyx ~ zzz` gives (P54): `yyzz ~ xxxx` in front of `zz.w`, three clauses and the premise once -/
theorem p54_of_cube (w : Word) (h1 : K (tri T F T) (tri B B B)) :
    K (tri T T (tri F F (tri B B w))) (tri T T (tri T T (tri T T w))) :=
  (MetaClose.k3 carry pullF pullB meet nest T T (Spine.Six.tail4 carry pullF pullB meet nest (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B B w))) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri B B B) w)) (carry _ _ F w
    (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT B) (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest B B B T B)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (nest F B (tri B B T) B w)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B w
    (Base6.exch_of carry pullF pullB meet nest eFBT T)) (nest B B (tri B T T) B w)))) (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (carry _ _ B w (Base6.n23 carry pullF pullB meet nest B B T T B)) (Base6.trans meet
    nest pullF (Base6.symm meet nest pullF (nest B B B (tri T T B) w)) (MetaClose.k1 carry pullF pullB meet nest (tri
    T T B) w (Base6.symm meet nest pullF h1)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T F T
    (tri T T B) w) (carry _ _ T w (Base6.exch_of carry pullF pullB meet nest eFTB B))) (Base6.trans meet nest pullF
    (Base6.n23 carry pullF pullB meet nest T T T (tri T B B) w) (MetaClose.k3 carry pullF pullB meet nest T T
    (Base6.n23 carry pullF pullB meet nest T T B B w)))))) w))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- (P54) gives `xyx ~ zzz`: the two words in front of `xx`, three clauses and the premise once, as `yyzz ~ xxxx` -/
theorem cube_of_p54 (v : Word) (h1 : K (tri T T (tri F F (tri B B v))) (tri T T (tri T T (tri T T v)))) :
    K (tri T F T) (tri B B B) :=
  (pullB T T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Spine.Six.flip4FB carry pullF pullB meet nest eFTB T) (Base6.glue_of carry pullF pullB meet nest T T T T B))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.tail4 carry pullF pullB meet nest (pullF T T _
    _ h1) B)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F B B B)))) (Base6.trans meet
    nest pullF (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT F) (Base6.glue_of
    carry pullF pullB meet nest F B B B T)) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest
    eFBT T) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B B T T))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `xxyxx ~ yyyyy` gives (P162): behind `xx`, five clauses bring the first side to `x.yyy.xxx.zzz.yyyyy.x.w`, the
premise is used once, and ten clauses bring `x.yyy.xxx.zzz.xxyxx.x.w` to the second side -/
theorem p162_of_fifth (w : Word) (h1 : K (tri T T (tri F T T)) (tri F F (tri F F F))) :
    K (tri T T (tri T F (tri F F (tri T T (tri T T (tri T F (tri F F (tri T T (tri T T w))))))))) (tri T T (tri T T
      (tri T F (tri F F (tri T T (tri T T (tri T T (tri T F (tri F F w))))))))) :=
  (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T F (MetaClose.k3 carry
    pullF pullB meet nest F F (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T F (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F F T T (tri T T w)))) (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest T F F (tri F T T) (tri T T w))) (carry _ _ T (tri T T w) (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
    nest eBFT T)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B F F F T))) (Base6.trans
    meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B)) (nest B B F F
    F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
    pullF pullB meet nest T (tri B (tri B F F) F) T T w)) (carry _ _ T w (Base6.trans meet nest pullF (nest B (tri B F
    F) F T T) (Base6.trans meet nest pullF (carry _ _ B T (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF
    pullB meet nest eBFT B))) (Base6.n23 carry pullF pullB meet nest B (tri B B F) F F T))))) (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF (nest T B (tri B B F) (tri F F T) w)) (MetaClose.k1 carry pullF pullB meet nest
    (tri F F T) w (Base6.exch_of carry pullF pullB meet nest eTBF F)))))) (Base6.symm meet nest pullF (Base6.n23 carry
    pullF pullB meet nest T T (tri B B (tri B F F)) (tri F F T) w))) (Base6.trans meet nest pullF (carry _ _ T w
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T (tri F F T)
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B F F))) (Base6.symm meet nest pullF (nest
    T B (tri B B F) F (tri F F T)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F (tri F F
    T) (Base6.exch_of carry pullF pullB meet nest eTBF F)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest (tri B B (tri B F F)) F F F T)) (Base6.glue_of carry pullF pullB meet nest
    B B (tri B F F) (tri F F F) T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry
    pullF pullB meet nest B B (Base6.trans meet nest pullF (nest B F F (tri F F F) T) (Base6.trans meet nest pullF
    (carry _ _ B T (Base6.symm meet nest pullF h1)) (Base6.symm meet nest pullF (nest B T T (tri F T T) T)))))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B T
    T) (tri F T T) T)) (MetaClose.k1 carry pullF pullB meet nest (tri F T T) T (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT T))
    (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F B B B T))) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT F)) (nest F F B B B))))))
    (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F (tri F B B) B) F T T T) (Base6.trans
    meet nest pullF (nest F (tri F B B) B F (tri T T T)) (carry _ _ F (tri T T T) (Base6.symm meet nest pullF
    (Spine.Six.flip4FB carry pullF pullB meet nest eTBF F)))))))) (Base6.n23 carry pullF pullB meet nest T F (tri (tri
    F T B) B B) (tri T T T) w)))) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF (tri
    (tri (tri F T B) B B) (tri T T T) w)))))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T
    F F F (tri B T (tri T T (tri (tri (tri F T B) B B) (tri T T T) w)))))) (Base6.trans meet nest pullF (Base6.symm
    meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri T F F) F B T (tri T T (tri (tri (tri F T B) B B)
    (tri T T T) w)))) (MetaClose.k1 carry pullF pullB meet nest T (tri T T (tri (tri (tri F T B) B B) (tri T T T) w))
    (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB T))))) (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri (tri T T F) F F) T (Base6.trans
    meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (nest (tri F T B) B B
    (tri T T T) w) (Base6.glue_of carry pullF pullB meet nest F T B (tri B B (tri T T T)) w))) (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest T T F T (tri B (tri B B (tri T T T)) w))))) (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest (tri (tri T T F) F F) T T (tri T F T) (tri B (tri B B (tri T T T))
    w)))) (Base6.trans meet nest pullF (carry _ _ (tri (tri T T F) F F) (tri B (tri B B (tri T T T)) w) (Base6.symm
    meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF T))) (MetaClose.k1 carry pullF pullB meet nest
    (tri B T (tri T T T)) (tri B (tri B B (tri T T T)) w) (nest T T F F F))))) (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri T (tri T F F) F)
    B T (tri T T T) (tri B (tri B B (tri T T T)) w))) (MetaClose.k1 carry pullF pullB meet nest (tri T T T) (tri B
    (tri B B (tri T T T)) w) (Base6.trans meet nest pullF (nest T (tri T F F) F B T) (carry _ _ T T (Base6.symm meet
    nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB T)))))) (Base6.trans meet nest pullF (MetaClose.k3
    carry pullF pullB meet nest (tri T (tri (tri T T F) F F) T) (tri T T T) (Base6.trans meet nest pullF (carry _ _ B
    w (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF
    pullB meet nest B B T T T)) (Spine.Six.flip4FB carry pullF pullB meet nest eBTF B)) (Base6.trans meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest B T T T F) (Base6.trans meet nest pullF (Base6.exch_of carry pullF
    pullB meet nest eBTF F) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F F))))))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B T (tri T T F) F w)) (MetaClose.k1 carry pullF
    pullB meet nest F w (Base6.exch_of carry pullF pullB meet nest eBTF F))))) (Base6.n23 carry pullF pullB meet nest
    (tri T (tri (tri T T F) F F) T) T T T (tri (tri T T (tri T F F)) F w)))) (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri (tri T T F) F F) T T (tri T T (tri (tri T T (tri
    T F F)) F w))) (Base6.n23 carry pullF pullB meet nest T (tri T T F) F F (tri T T (tri T T (tri (tri T T (tri T F
    F)) F w))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F (tri F F (tri T T (tri T
    T (tri (tri T T (tri T F F)) F w))))) (MetaClose.k3 carry pullF pullB meet nest T T (MetaClose.k3 carry pullF
    pullB meet nest T F (MetaClose.k3 carry pullF pullB meet nest F F (MetaClose.k3 carry pullF pullB meet nest T T
    (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet
    nest T T (tri T F F) F w) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.glue_of carry pullF pullB meet nest
    T F F F w)))))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- (P162) gives `xxyxx ~ yyyyy`: the same fifteen clauses, with (P162) once, tie the two words between
`xx.x.yyy.xxx.zzz` and `x.v` -/
theorem fifth_of_p162 (v : Word) (h1 : K (tri T T (tri T F (tri F F (tri T T (tri T T (tri T F (tri F F (tri T T (tri
  T T v))))))))) (tri T T (tri T T (tri T F (tri F F (tri T T (tri T T (tri T T (tri T F (tri F F v)))))))))) :
    K (tri T T (tri F T T)) (tri F F (tri F F F)) :=
  (pullB T v _ _ (pullF (tri T T T) (tri B B B) _ _ (pullF T (tri F F F) _ _ (pullF T T _ _ (Base6.symm meet nest
    pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest T (tri F F F) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest (tri T T T) (tri B B B) (tri F F (tri F F F)) T v)) (carry _ _ (tri T T T)
    v (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri B B B) F F (tri
    F F F) T)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri F F F) T (Base6.trans meet
    nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B B F F) (Base6.symm meet
    nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF F))) (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.glue_of carry pullF pullB meet nest T B B B F)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry
    pullF pullB meet nest eTBF T))))) (nest (tri T T B) B B (tri F F F) T))) (Base6.trans meet nest pullF (carry _ _
    (tri T T B) T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of
    carry pullF pullB meet nest B B F F F)) (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B)) (Base6.trans meet
    nest pullF (Base6.glue_of carry pullF pullB meet nest B F F F T) (Base6.trans meet nest pullF (Base6.exch_of carry
    pullF pullB meet nest eBFT T) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T T))))))
    (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T B (tri F (tri F F T) T) T)
    (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B F
    (tri F F T) T T)) (MetaClose.k1 carry pullF pullB meet nest T T (Base6.exch_of carry pullF pullB meet nest eBFT
    T)))))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F F (tri (tri T T T) (tri T T
    (tri (tri F F (tri F T T)) T T)) v)) (MetaClose.k3 carry pullF pullB meet nest T F (MetaClose.k3 carry pullF pullB
    meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest
    (tri T T T) T T (tri (tri F F (tri F T T)) T T) v) (MetaClose.k3 carry pullF pullB meet nest (tri T T T) T
    (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri F F (tri F T T)) T T v) (Base6.n23
    carry pullF pullB meet nest T F F (tri F T T) (tri T T v))))) (Base6.trans meet nest pullF (Base6.glue_of carry
    pullF pullB meet nest T T T T (tri T F (tri F (tri F T T) (tri T T v)))) (MetaClose.k3 carry pullF pullB meet nest
    T T (MetaClose.k3 carry pullF pullB meet nest T T (MetaClose.k3 carry pullF pullB meet nest T F (Base6.n23 carry
    pullF pullB meet nest F F T T (tri T T v)))))))))))) (Base6.trans meet nest pullF h1 (MetaClose.k3 carry pullF
    pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest T F (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest
    pullF (MetaClose.k3 carry pullF pullB meet nest T T (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
    nest eBTF (tri F F v))) (MetaClose.k3 carry pullF pullB meet nest B T (Base6.symm meet nest pullF (Base6.n23 carry
    pullF pullB meet nest T T F F v)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
    pullF pullB meet nest B T T (tri T F F) v)) (carry _ _ B v (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.exch_of carry pullF pullB meet nest eBTF F)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest B T T T F)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF
    pullB meet nest eBTF B))))))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T T (tri B
    (tri (tri B B T) T T) v)))))) (Base6.exch_of carry pullF pullB meet nest eTFB (tri T (tri T T T) (tri B (tri (tri
    B B T) T T) v)))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet
    nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B T (tri T T T) (tri B (tri (tri B
    B T) T T) v))) (carry _ _ F (tri B (tri (tri B B T) T T) v) (Base6.trans meet nest pullF (Base6.exch_of carry
    pullF pullB meet nest eBTF T) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F T))))))
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri T (tri T T F) T) (tri B (tri (tri B
    B T) T T) v)))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F (tri F F (tri T (tri T
    T F) T)) (tri B (tri (tri B B T) T T) v)))) (Base6.trans meet nest pullF (carry _ _ T (tri B (tri (tri B B T) T T)
    v) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB (tri T (tri T T F) T))
    (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
    carry pullF pullB meet nest F B T (tri T T F) T)) (carry _ _ F T (Base6.exch_of carry pullF pullB meet nest eBTF
    F)))))) (Base6.symm meet nest pullF (nest T F F (tri F (tri T T (tri T F F)) T) (tri B (tri (tri B B T) T T)
    v))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T F
    F) F (tri T T (tri T F F)) T (tri B (tri (tri B B T) T T) v)) (MetaClose.k3 carry pullF pullB meet nest (tri T F
    F) F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri T T
    (tri T F F)) T (Base6.n23 carry pullF pullB meet nest B (tri B B T) T T v)) (Base6.symm meet nest pullF (Base6.n23
    carry pullF pullB meet nest (tri T T (tri T F F)) T B (tri B B T) (tri T T v)))) (Base6.trans meet nest pullF
    (carry _ _ (tri T T (tri T F F)) (tri T T v) (Base6.exch_of carry pullF pullB meet nest eTBF T)) (Base6.trans meet
    nest pullF (nest T T (tri T F F) (tri B B (tri B F T)) (tri T T v)) (carry _ _ T (tri T T v) (Base6.trans meet
    nest pullF (MetaClose.k3 carry pullF pullB meet nest T (tri T F F) (Base6.symm meet nest pullF (Base6.n23 carry
    pullF pullB meet nest B B B F T))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F F
    (tri B (tri B B F) T)) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri B B F) T)) (carry _
    _ F T (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT F) (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest B B B T F))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (nest F B (tri B B T) F T)) (MetaClose.k1 carry pullF pullB meet nest F T (Base6.exch_of carry pullF pullB meet
    nest eFBT T))))))))))))) (Base6.trans meet nest pullF (nest T F F F (tri T (tri T T (tri (tri B B (tri B T T)) F
    T)) (tri T T v))) (MetaClose.k3 carry pullF pullB meet nest T (tri F F F) (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T T T (tri (tri B B (tri B T T)) F T) (tri T T v)))
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T T T) (tri (tri B B (tri B T T)) F T) T T
    v))) (Base6.trans meet nest pullF (carry _ _ (tri T T T) v (Base6.trans meet nest pullF (nest (tri B B (tri B T
    T)) F T T T) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri F T T) T (Base6.symm meet
    nest pullF (Base6.glue_of carry pullF pullB meet nest B B B T T))) (nest (tri B B B) T T (tri F T T) T))))
    (Base6.n23 carry pullF pullB meet nest (tri T T T) (tri B B B) (tri T T (tri F T T)) T v)))))))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `xyx ~ yxy` gives (G*): `xxyy` and `yyxx` between `y` and `y.w`, the premise six times and four clauses -/
theorem pdual_of_braid (w : Word) (h1 : K (tri T F T) (tri F T F)) :
    K (tri T T (tri F F w)) (tri F F (tri T T w)) :=
  (Spine.Six.flip4BF carry pullF pullB meet nest (pullB F w _ _ (Base6.trans meet nest pullF (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F w (nest F T T F F)) (Base6.trans
    meet nest pullF (nest F (tri T T F) F F w) (carry _ _ F w (Spine.Six.flip4FB carry pullF pullB meet nest eTFB
    T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri T F
    F) F B w) (Base6.symm meet nest pullF (nest F T F F (tri F B w)))) (Base6.trans meet nest pullF (MetaClose.k1
    carry pullF pullB meet nest F (tri F B w) (Base6.symm meet nest pullF h1)) (nest T F T F (tri F B w)))))
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T (tri F B w) (Base6.symm meet nest pullF
    h1)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri T
    F T) F B w)) (MetaClose.k1 carry pullF pullB meet nest B w (Base6.trans meet nest pullF (Base6.n23 carry pullF
    pullB meet nest T T F T F) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.symm
    meet nest pullF h1)) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF T)))))))
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest B T (tri T T T) B w) (carry _ _ B w (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T T T
    T B)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFTB T))) (Base6.trans meet nest
    pullF (MetaClose.k1 carry pullF pullB meet nest T T h1) (nest F T F T T))) (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (carry _ _ F T h1) (Base6.n23 carry pullF pullB meet nest F F T F T)) (Base6.trans
    meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F h1) (Base6.symm meet nest pullF (Base6.n23 carry
    pullF pullB meet nest F F F T F))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B F (tri F F
    T) F w)) (MetaClose.k1 carry pullF pullB meet nest F w (Base6.trans meet nest pullF (Base6.exch_of carry pullF
    pullB meet nest eBFT T) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F T T)))))))))
    w)

include carry pullF pullB eBTF meet nest in
/-- the squares of `x` and `y` commute, in front of one word; then so do those of `x` and `z`: the cube of `x` behind
them carries `z` to `y` -/
theorem commute_third (h : K (tri T T (tri F F v)) (tri F F (tri T T v))) (w : Word) :
    K (tri T T (tri B B w)) (tri B B (tri T T w)) :=
  (Spine.Six.tail4 carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.glue_of carry pullF pullB meet nest B B T T T)) (Spine.Six.flip4FB carry pullF pullB meet nest eBTF
    B))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri B T T) T F))) (Base6.trans meet
    nest pullF (carry _ _ T F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T B T T T)) (Base6.trans
    meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBTF T) (nest T T T T F)))) (Base6.trans meet nest
    pullF (Base6.n23 carry pullF pullB meet nest T T (tri T T T) F F) (MetaClose.k3 carry pullF pullB meet nest T T
    (Spine.Six.flip4FB carry pullF pullB meet nest h T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T F F) T T)) (Base6.trans meet
    nest pullF (MetaClose.k1 carry pullF pullB meet nest T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF
    pullB meet nest eBTF F))) (nest B T (tri T T F) T T))) (Base6.trans meet nest pullF (carry _ _ B T (Base6.trans
    meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F T) (Base6.symm meet nest pullF (Base6.exch_of carry
    pullF pullB meet nest eBTF T)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B T (tri T
    T T) T) (MetaClose.k3 carry pullF pullB meet nest B B (Base6.n23 carry pullF pullB meet nest T T T T T)))))) w)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- (G*) gives `xyx ~ yxy`: the two words in front of `zzyyxx`, where the squares of two letters commute
(`commute_third`) -/
theorem braid_of_pdual (v : Word) (h1 : K (tri T T (tri F F v)) (tri F F (tri T T v))) :
    K (tri T F T) (tri F T F) :=
  (pullB B (tri B (tri F F T) T) _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
    pullF (MetaClose.k3 carry pullF pullB meet nest (tri T F T) B (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (nest B F F T T)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF
    pullB meet nest h1 B)) (nest B T T F F)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
    carry pullF pullB meet nest (tri T F T) B B (tri T T F) F)) (carry _ _ (tri T F T) F (Base6.symm meet nest pullF
    (commute_third carry pullF pullB eBTF meet nest h1 F))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (nest (tri T F T) T T (tri B B F) F)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri
    B B F) F (Spine.Six.flip4FB carry pullF pullB meet nest eFTB T)) (nest (tri T T T) T B (tri B B F) F))))
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ (tri T T T) F (Base6.exch_of carry pullF
    pullB meet nest eTBF F)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T T T) B B (tri
    B F F) F) (Base6.glue_of carry pullF pullB meet nest T T T B (tri B (tri B F F) F)))) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB (tri B (tri B F F) F))) (Base6.trans
    meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F T (Base6.trans meet nest pullF (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (nest B B F F F)) (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B))) (Base6.symm
    meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri B F F) F T))) (Base6.trans meet nest pullF (carry
    _ _ T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T B F F F))
    (Spine.Six.flip4FB carry pullF pullB meet nest eBFT T)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF
    pullB meet nest T F F F T) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB T)
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B T)))))) (Base6.symm meet nest pullF
    (nest T F (tri F F B) T T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
    pullB meet nest T T (Base6.exch_of carry pullF pullB meet nest eTFB B)) (nest F F (tri F B B) T T)) (Base6.trans
    meet nest pullF (carry _ _ F T (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B B T)
    (commute_third (F := T) (T := F) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF h1) T))) (Base6.n23
    carry pullF pullB meet nest F B B (tri F F T) T))))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB
    meet nest F T F B (tri B (tri F F T) T))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `xyxyz` and `zyzyx` read at the cubes: in the second word `yyy.xxx` becomes `xxx.zzz` and then `zzz.xxx` becomes
`xxx.yyy`, six clauses, so the two words end alike and leave `xxx ~ zzz` -/
theorem level_TFTFB (h1 : K (tri T T (tri T F (tri F F (tri T T (tri T F (tri F F (tri B B B))))))) (tri B B (tri B F
  (tri F F (tri B B (tri B F (tri F F (tri T T T)))))))) :
    K (tri T T T) (tri B B B) :=
  (pullB F (tri F F (tri T T (tri T F (tri F F (tri B B B))))) _ _ (Base6.trans meet nest pullF (Base6.glue_of carry
    pullF pullB meet nest T T T F (tri F F (tri T T (tri T F (tri F F (tri B B B)))))) (Base6.trans meet nest pullF h1
    (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (MetaClose.k3 carry pullF pullB meet
    nest B F (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest B F (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest F F T T T)) (Spine.Six.flip4FB carry pullF pullB meet nest eFTB F)))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F (tri F T T) T
    B)) (carry _ _ B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F
    T T T)) (Spine.Six.flip4FB carry pullF pullB meet nest eFTB F)) (Base6.trans meet nest pullF (Base6.glue_of carry
    pullF pullB meet nest F T T T B) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB B)
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T B B)))))))) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (nest B T (tri T T B) B B)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
    pullB meet nest B B (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF B) (Base6.symm
    meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F B)))) (Base6.glue_of carry pullF pullB meet nest T
    (tri T T F) B B B))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B T (tri T T F) (tri B
    B B)))) (Base6.trans meet nest pullF (carry _ _ B (tri B B B) (Base6.trans meet nest pullF (Base6.exch_of carry
    pullF pullB meet nest eBTF F) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F F))))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B T (tri T T F) F (tri B B B))) (MetaClose.k1 carry
    pullF pullB meet nest F (tri B B B) (Base6.exch_of carry pullF pullB meet nest eBTF F)))))))) (Base6.trans meet
    nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B B F (tri F F (tri (tri T T
    (tri T F F)) F (tri B B B))))) (MetaClose.k3 carry pullF pullB meet nest (tri B B B) F (MetaClose.k3 carry pullF
    pullB meet nest F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T F F) F (tri
    B B B)) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.glue_of carry pullF pullB meet nest T F F F (tri B B
    B)))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `xyxzx` and `yxyzy` read at the cubes: in the second word `yyy.xxx` becomes `xxx.zzz` and then `zzz.yyy` becomes
`yyy.xxx`, six clauses, so the two words begin alike and leave `xxx ~ yyy` -/
theorem level_TFTBT (h1 : K (tri T T (tri T F (tri F F (tri T T (tri T B (tri B B (tri T T T))))))) (tri F F (tri F T
  (tri T T (tri F F (tri F B (tri B B (tri F F F)))))))) :
    K (tri T T T) (tri F F F) :=
  (pullF B B _ _ (pullF T B _ _ (pullF T T _ _ (pullF F F _ _ (pullF T F _ _ (pullF T T _ _ (Base6.trans meet nest
    pullF h1 (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3
    carry pullF pullB meet nest F F (Base6.exch_of carry pullF pullB meet nest eFTB (tri F F (tri F B (tri B B (tri F
    F F)))))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F T T (tri T B (tri F F (tri F
    B (tri B B (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF
    pullB meet nest (tri F F T) T T B (tri F F (tri F B (tri B B (tri F F F)))))) (Base6.trans meet nest pullF
    (MetaClose.k1 carry pullF pullB meet nest B (tri F F (tri F B (tri B B (tri F F F)))) (Spine.Six.flip4FB carry
    pullF pullB meet nest eFTB F)) (MetaClose.k3 carry pullF pullB meet nest (tri (tri F T T) T B) B (Base6.symm meet
    nest pullF (Base6.n23 carry pullF pullB meet nest F F F B (tri B B (tri F F F)))))))) (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B (tri F (tri F F B) (tri B B (tri F F F)))
    (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F T T T B) (Base6.exch_of carry pullF
    pullB meet nest eFTB B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
    meet nest (tri T T (tri T B B)) B F (tri F F B) (tri B B (tri F F F)))) (nest T T (tri T B B) (tri B F (tri F F
    B)) (tri B B (tri F F F))))) (Base6.trans meet nest pullF (carry _ _ T (tri B B (tri F F F)) (Base6.trans meet
    nest pullF (MetaClose.k3 carry pullF pullB meet nest T (tri T B B) (Base6.trans meet nest pullF (Base6.exch_of
    carry pullF pullB meet nest eBFT B) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T
    B)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T B B (tri F (tri F F T) B))
    (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B F (tri F F T) B)) (carry _ _ B B
    (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT T) (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F F F T T))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (nest B F (tri F F T) T B)) (MetaClose.k1 carry pullF pullB meet nest T B (Base6.exch_of carry pullF pullB meet
    nest eBFT T)))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri (tri F F (tri F
    T T)) T B) (tri B B (tri F F F))) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T (tri (tri F F (tri F T T)) T B)
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B F F F))) (Base6.n23 carry pullF pullB meet
    nest T (tri F F (tri F T T)) T B (tri B (tri B F F) F))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB
    meet nest T F F (tri F T T) (tri T B (tri B (tri B F F) F))) (MetaClose.k3 carry pullF pullB meet nest T F
    (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T T (tri T B (tri B (tri B F F) F)))
    (MetaClose.k3 carry pullF pullB meet nest F F (MetaClose.k3 carry pullF pullB meet nest T T (MetaClose.k3 carry
    pullF pullB meet nest T B (Base6.n23 carry pullF pullB meet nest B B F F F))))))))))))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `xyzyx` and `yxzxy` read at the cubes: in the second word `yyy.xxx` becomes `xxx.zzz`, the lap `z^6` becomes
`y^6`, and the cube of `y` passes `yyy` as `zzz`; the two words begin alike and leave `xxx ~ yyy` -/
theorem level_TFBFT (h1 : K (tri T T (tri T F (tri F F (tri B B (tri B F (tri F F (tri T T T))))))) (tri F F (tri F T
  (tri T T (tri B B (tri B T (tri T T (tri F F F)))))))) :
    K (tri T T T) (tri F F F) :=
  (pullF F F _ _ (pullF B F _ _ (pullF B B _ _ (pullF F F _ _ (pullF T F _ _ (pullF T T _ _ (Base6.trans meet nest
    pullF h1 (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3
    carry pullF pullB meet nest F F (Base6.exch_of carry pullF pullB meet nest eFTB (tri B B (tri B T (tri T T (tri F
    F F)))))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F T T (tri T B (tri B B (tri B
    T (tri T T (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF
    pullB meet nest (tri F F T) T T B (tri B B (tri B T (tri T T (tri F F F)))))) (MetaClose.k1 carry pullF pullB meet
    nest B (tri B B (tri B T (tri T T (tri F F F)))) (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB
    meet nest eFTB F) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F T T T B)
    (Base6.exch_of carry pullF pullB meet nest eFTB B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest (tri T T (tri T B B)) B (Base6.trans meet nest pullF (MetaClose.k3 carry
    pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
    meet nest B T T T (tri F F F))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri T T T) F
    F F)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri (tri T T T) F F) F))))
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T T (tri T B B)) B B (tri B B (tri (tri T
    T T) F F)) F))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T B B) (tri B B
    (tri B B (tri (tri T T T) F F))) F) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (nest T B B (tri B B (tri B B (tri (tri T T T) F F))) F) (carry _ _ T F (Base6.trans
    meet nest pullF (ThmEN.lapF carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest (tri (tri T T T) F F))
    (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest F F (MetaClose.k3 carry pullF pullB meet nest F F (nest T T T F F)))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F (tri T
    (tri T T F) F))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F F F) F T (tri T T
    F) F)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri T T F) F (Base6.trans meet
    nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT F)) (nest F B F F F)))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri F (tri B F F) F) T T F F)) (MetaClose.k1 carry
    pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F (tri B F F) F T T)
    (carry _ _ F T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet
    nest eBFT B)) (nest B B F F F)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F B (tri B F
    F) F T) (MetaClose.k3 carry pullF pullB meet nest F B (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF
    pullB meet nest eBFT B))))))))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F (tri
    (tri F B (tri (tri B B F) F F)) F F) F) (MetaClose.k3 carry pullF pullB meet nest T F (Base6.trans meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F (tri F B (tri (tri B B F) F F)) F F F) (Base6.trans meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F F B (tri (tri B B F) F F) (tri F F F)) (MetaClose.k3 carry pullF pullB
    meet nest F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri B B F) F F (tri F F F))
    (Base6.n23 carry pullF pullB meet nest B B B F (tri F F (tri F F F)))))))))))))))))))))

end Lines
end TowerRules
end Tristar3
