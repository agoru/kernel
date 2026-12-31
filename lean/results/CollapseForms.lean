module

prelude
public import Base6
public import MetaClose
public import SpineSix
public import Any3

/-! The collapse forms at length three. Two words of three letters that the heap separates, other than `x y x` and
`z y z` at three letters, tie the letters: each theorem takes the tie of the two words as its premise and concludes
`T ~ F`, over the lines it names. The pairs are 240. For each class of pairs under a renaming of the letters and an
exchange of the two words, at least one theorem has its derivation written out, each step a line of the eleven, a rule
of `Base6`, the premise at a place, or the cancellation of a context. Another pair is that theorem at the letters
renamed; or, where the two words differ in one place, the cancellation of the two others ties the two letters that stand
there. A tie of two letters gives the third by one exchange, whose pivot is one of the two (`MetaClose.collapse_third`,
`collapse_third_back`). A theorem that names four or five exchanges may take another, read off three of them (`Any3`).
-/

@[expose] public section

namespace Tristar3
namespace Collapse
namespace Six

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

include carry pullF pullB eBTF meet nest in
/-- two tied letters tie the third, `MetaClose.collapse_third` from the other side of the clause:
`[T T [T F T]] ~ [B T [T T T]] ~ [T T [T T T]]` by the clause and the tie, then the pulls -/
theorem collapse_third_back (h : K B T) : K F T :=
  (MetaClose.mp carry pullF pullB meet nest T T F T (pullF T T _ _ (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.exch_of carry pullF pullB meet nest eBTF T)) (MetaClose.k1 carry pullF pullB meet nest T (tri T T T)
    h))))

include carry pullF pullB meet nest in
/-- a word `b` that passes `a` in front of `a` passes the cube of `a`: `[a b a] ~ [b a a]` gives
`[a a [a b a]] ~ [b a [a a a]]` -/
theorem cube_pass {a b : Word} (h : K (tri a b a) (tri b a a)) : K (tri a a (tri a b a)) (tri b a (tri a a a)) :=
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest a a h) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest a a b a a)) (Base6.trans meet nest pullF (carry
    _ _ a a h) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest a b a a a)) (Base6.trans meet nest pullF
    (MetaClose.k1 carry pullF pullB meet nest a a h) (Base6.glue_of carry pullF pullB meet nest b a a a a))))))

include carry pullF pullB meet nest in
/-- `TTT ~ TTF` ties `T` and `F` -/
theorem col3_TTT_TTF (h : K (tri T T T) (tri T T F)) : K T F :=
  have q1 : K (tri T T (tri T F F)) (tri T T (tri F F F)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest T T T F F)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
    meet nest _ _ F F h) (Base6.glue_of carry pullF pullB meet nest T T F F F)))
  have q2 : K F T := (pullB F F F T (pullF T T (tri F F F) (tri T F F) (Base6.symm meet nest pullF q1)))
  (Base6.symm meet nest pullF q2)

include carry pullF pullB eFTB meet nest in
/-- `TTT ~ TTB` ties `T` and `F`: `col3_TTT_TTF` at the letters renamed -/
theorem col3_TTT_TTB (h : K (tri T T T) (tri T T B)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_TTT_TTF (F := B) (T := T) carry pullF pullB meet nest h))))

include carry pullF pullB meet nest in
/-- `FFT ~ FFF` ties `T` and `F`: `col3_TTT_TTF` at the letters renamed -/
theorem col3_FFT_FFF (h : K (tri F F T) (tri F F F)) : K T F :=
  (Base6.symm meet nest pullF (col3_TTT_TTF (F := T) (T := F) carry pullF pullB meet nest (Base6.symm meet nest pullF
    h)))

include carry pullF pullB eTFB meet nest in
/-- `FFF ~ FFB` ties `T` and `F`: `col3_TTT_TTF` at the letters renamed -/
theorem col3_FFF_FFB (h : K (tri F F F) (tri F F B)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TTT_TTF (F := B) (T := F) carry pullF pullB meet nest h)))

include carry pullF pullB eFBT meet nest in
/-- `BBT ~ BBB` ties `T` and `F`: `T` and `B` by the cancellation, and the exchange at `B` ties `F` -/
theorem col3_BBT_BBB (h : K (tri B B T) (tri B B B)) : K T F :=
  (meet T F B (pullF B B T B h) (MetaClose.collapse_third (F := T) (B := F) (T := B) carry pullF pullB meet nest eFBT
    (pullF B B T B h)))

include carry pullF pullB eTBF meet nest in
/-- `BBF ~ BBB` ties `T` and `F`: `F` and `B` by the cancellation, and the exchange at `B` ties `T` -/
theorem col3_BBF_BBB (h : K (tri B B F) (tri B B B)) : K T F :=
  (meet T F B (MetaClose.collapse_third (F := F) (B := T) (T := B) carry pullF pullB meet nest eTBF (pullF B B F B h))
    (pullF B B F B h))

include carry pullF pullB eFTB meet nest in
/-- `TTT ~ TBT` ties `T` and `F` -/
theorem col3_TTT_TBT (h : K (tri T T T) (tri T B T)) : K T F :=
  have q1 : K (tri F T (tri T T T)) (tri F T (tri T B T)) := (Base6.c3_of carry pullF pullB meet nest _ _ F T h)
  have q2 : K (tri F T (tri T T T)) (tri T T (tri T B T)) := (Base6.exch_of carry pullF pullB meet nest eFTB T)
  have q3 : K F T := (pullB T T F T (pullB B T (tri F T T) (tri T T T) (Base6.trans meet nest pullF (Base6.glue_of
    carry pullF pullB meet nest F T T B T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet
    nest pullF q1) q2) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T T B T))))))
  (Base6.symm meet nest pullF q3)

include carry pullF pullB meet nest in
/-- `TTT ~ TFT` ties `T` and `F`: `T` and `F` by the cancellation -/
theorem col3_TTT_TFT (h : K (tri T T T) (tri T F T)) : K T F :=
  (MetaClose.mp carry pullF pullB meet nest T T T F h)

include carry pullF pullB meet nest in
/-- `FTF ~ FFF` ties `T` and `F`: `T` and `F` by the cancellation -/
theorem col3_FTF_FFF (h : K (tri F T F) (tri F F F)) : K T F :=
  (MetaClose.mp carry pullF pullB meet nest F F T F h)

include carry pullF pullB eTFB meet nest in
/-- `FFF ~ FBF` ties `T` and `F`: `col3_TTT_TBT` at the letters renamed -/
theorem col3_FFF_FBF (h : K (tri F F F) (tri F B F)) : K T F :=
  (Base6.symm meet nest pullF (col3_TTT_TBT (F := T) (B := B) (T := F) carry pullF pullB eTFB meet nest h))

include carry pullF pullB eFBT meet nest in
/-- `BTB ~ BBB` ties `T` and `F`: `T` and `B` by the cancellation, and the exchange at `B` ties `F` -/
theorem col3_BTB_BBB (h : K (tri B T B) (tri B B B)) : K T F :=
  (meet T F B (MetaClose.mp carry pullF pullB meet nest B B T B h) (MetaClose.collapse_third (F := T) (B := F) (T :=
    B) carry pullF pullB meet nest eFBT (MetaClose.mp carry pullF pullB meet nest B B T B h)))

include carry pullF pullB eTBF meet nest in
/-- `BFB ~ BBB` ties `T` and `F`: `F` and `B` by the cancellation, and the exchange at `B` ties `T` -/
theorem col3_BFB_BBB (h : K (tri B F B) (tri B B B)) : K T F :=
  (meet T F B (MetaClose.collapse_third (F := F) (B := T) (T := B) carry pullF pullB meet nest eTBF (MetaClose.mp
    carry pullF pullB meet nest B B F B h)) (MetaClose.mp carry pullF pullB meet nest B B F B h))

include carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest in
/-- `TTT ~ TFB` ties `T` and `F` -/
theorem col3_TTT_TFB (h : K (tri T T T) (tri T F B)) : K T F :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB B F B T (Base6.symm meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB T F (tri B F T) (tri T B F)
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB B T (tri B F (tri T T
  F)) (tri (tri T B F) T F) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri T B F) T F B T) (carry _ _ (tri T B F) T
  (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF (nest T B F (tri T T T) T) (Base6.trans meet nest
  pullF (Base6.n23 carry pullF pullB meet nest T B F (tri T T T) T) (Base6.c3_of carry pullF pullB meet nest _ _ T B
  (Base6.n23 carry pullF pullB meet nest F T T T T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.exch_of carry pullF pullB meet nest eFTB T)) (Base6.c3_of
  carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T B T))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B T (tri T T B)
  T)) (Base6.trans meet nest pullF (carry _ _ T T (Base6.exch_of carry pullF pullB meet nest eBTF B)) (carry _ _ T T
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF h))))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest T T T T T))) (carry _ _ T T (carry _ _ T T h))) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (nest T T (tri T F B) T T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _
  _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm
  meet nest pullF eBTF)) B))) (nest B T (tri T T B) T T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (carry _ _ B T (Base6.n23 carry pullF pullB meet nest T T T B T)) (carry _ _ B T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFTB)) T))))
  (Base6.trans meet nest pullF (carry _ _ B T (Base6.c3_of carry pullF pullB meet nest _ _ F T h)) (Base6.trans meet
  nest pullF (carry _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T T F B)))
  (Base6.symm meet nest pullF (nest B F (tri T T F) B T)))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest B F T T F)) (Base6.symm meet nest pullF (nest B F T T F))))))) (pullB F
  B (tri B F T) (tri T F B) (pullB F B (tri (tri B F T) F B) (tri (tri T F B) F B) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ F B (nest B F T F B)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _
  F B (Base6.n23 carry pullF pullB meet nest B F T F B)) (Base6.c1_of carry pullF pullB meet nest _ _ F B (Base6.c3_of
  carry pullF pullB meet nest _ _ B F (Base6.symm meet nest pullF h))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest B F T T T))) (nest B (tri F T T) T F B)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB
  meet nest B (tri F T T) T F B) (Base6.c3_of carry pullF pullB meet nest _ _ B (tri F T T) (Base6.symm meet nest
  pullF h))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest B (tri F T T) T T T)) (Base6.trans meet nest pullF (carry _ _ B T (nest F T T T T)) (carry _ _
  B T (Base6.n23 carry pullF pullB meet nest F T T T T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (carry _ _ B T (Base6.exch_of carry pullF pullB meet nest eFTB T)) (carry _ _ B T (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T T B T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest
  B T (tri T T B) T T)) (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.exch_of carry pullF pullB meet nest
  eBTF B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of
  carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF
  h))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T T T T))) (nest T (tri T T T) T T T))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri T T T) T T T) (Base6.c3_of carry pullF
  pullB meet nest _ _ T (tri T T T) h)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T T
  (tri T F B)) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest T T T F B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ T T (Base6.symm meet nest pullF (nest T T T F B))) (Base6.trans meet nest pullF (Base6.c3_of
  carry pullF pullB meet nest _ _ T T (Base6.c1_of carry pullF pullB meet nest _ _ F B h)) (Base6.c3_of carry pullF
  pullB meet nest _ _ T T (nest T F B F B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri F B F) B)) (Base6.symm meet nest pullF (nest T T T
  (tri F B F) B))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ (tri F B F) B h)
  (Base6.symm meet nest pullF (nest (tri T F B) F B F B)))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (pullB B B (tri F T F) (tri T F B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (pullF B B (tri F (tri T F B) B) (tri (tri T F B) B B) (Base6.symm meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B (tri T F B) B B)) (Base6.trans meet
  nest pullF (carry _ _ B B (Base6.symm meet nest pullF (pullB F B (tri B F (tri T F B)) (tri B (tri T F B) B)
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ F B (carry _ _ B B (Base6.symm meet nest pullF h))) (nest B (tri T T T)
  B F B)) (Base6.trans meet nest pullF (carry _ _ B B (nest T T T B F)) (carry _ _ B B (Base6.n23 carry pullF pullB
  meet nest T T T B F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ B B (Base6.symm meet
  nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFTB))
  F))) (carry _ _ B B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T T T F)))) (Base6.trans
  meet nest pullF (carry _ _ B B (carry _ _ F F h)) (Base6.symm meet nest pullF (nest B F (tri T F B) F B)))))))))
  (Base6.n23 carry pullF pullB meet nest B B F (tri T F B) B)))))) (Base6.symm meet nest pullF (nest F T F B B))))))
  (Base6.symm meet nest pullF (pullF F B (tri B B F) (tri F T F) (Base6.symm meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (pullF F F (tri (tri F B B) B F) (tri F B (tri F T F)) (Base6.symm meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  F B F T F))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest
  pullF (nest F B F T F))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F B F) T F))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F (tri F B F) T F)) (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) F))) (nest T F (tri F F F) T F)))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F (tri F F F) T F)
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (nest F F F T F)) (Base6.c3_of carry
  pullF pullB meet nest _ _ T F (Base6.n23 carry pullF pullB meet nest F F F T F)))) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) F))) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T F B F (tri F F F))) (Base6.symm meet nest pullF (nest T F B
  F (tri F F F))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ F (tri F F F) (Base6.symm meet nest pullF h)) (Base6.trans meet nest
  pullF (nest T T T F (tri F F F)) (Base6.n23 carry pullF pullB meet nest T T T F (tri F F F)))) (Base6.trans meet
  nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.exch_of carry pullF pullB meet nest eTFB F))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F F F B F))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F
  (tri F F B) F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T F (Base6.exch_of carry
  pullF pullB meet nest eTFB B)) (Base6.trans meet nest pullF (carry _ _ T F (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F F F B B))) (Base6.symm meet nest pullF (nest T F (tri F F B) B F)))) (Base6.trans meet
  nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B F (Base6.exch_of carry pullF pullB meet nest eTFB B))
  (Base6.trans meet nest pullF (nest F F (tri F B B) B F) (Base6.n23 carry pullF pullB meet nest F F (tri F B B) B
  F))))))))) (Base6.trans meet nest pullF (nest F B B B F) (Base6.n23 carry pullF pullB meet nest F B B B F)))))))))))
  (pullB B F B F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (pullF F B (tri B B F) (tri F T F)
  (Base6.trans meet nest pullF (pullF F F (tri F B (tri B B F)) (tri (tri F B F) T F) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B B F))) (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (nest F B B B F)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F B B) B F)))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest F F (tri F B B) B F)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ B F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eTFB)) B))) (nest T F (tri F F B) B F)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ T F (Base6.n23 carry pullF pullB meet nest F F F B B)) (Base6.trans meet
  nest pullF (carry _ _ T F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet
  nest pullF (Base6.symm meet nest pullF eTFB)) B))) (Base6.n23 carry pullF pullB meet nest T T F (tri F F B) F)))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest
  F F F B F)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest
  pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) F)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F (tri F F F))))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T T T F (tri F F
  F))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F (tri F F F) h) (nest T F B F (tri F
  F F)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F B F (tri F F F)) (Base6.trans meet
  nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.exch_of carry pullF pullB meet nest eBFT F))
  (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  F F F T F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _
  _ T F (Base6.symm meet nest pullF (nest F F F T F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T F (tri F F F) T F)) (Base6.symm meet nest pullF (nest T F (tri F F F) T
  F)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T F (Base6.exch_of carry pullF pullB
  meet nest eTFB F)) (Base6.trans meet nest pullF (nest F F (tri F B F) T F) (Base6.n23 carry pullF pullB meet nest F
  F (tri F B F) T F))))))) (Base6.trans meet nest pullF (nest F B F T F) (Base6.n23 carry pullF pullB meet nest F B F
  T F)))) (pullB B B (tri F T F) (tri T F B) (pullF B B (tri (tri F T F) B B) (tri (tri T F B) B B) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B (tri F T F) B B)) (Base6.trans
  meet nest pullF (carry _ _ B B (pullB F B (tri B (tri F T F) B) (tri B (tri T F B) B) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F B
  (Base6.n23 carry pullF pullB meet nest B F T F B)) (Base6.c1_of carry pullF pullB meet nest _ _ F B (Base6.c3_of
  carry pullF pullB meet nest _ _ B F (Base6.symm meet nest pullF h)))) (Base6.trans meet nest pullF (nest B F (tri T
  T T) F B) (carry _ _ B B (Base6.n23 carry pullF pullB meet nest F T T T F)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ B B (Base6.exch_of carry pullF pullB meet nest eFTB F)) (carry _ _ B B
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T B F)))) (Base6.trans meet nest pullF (carry
  _ _ B B (Base6.symm meet nest pullF (nest T T T B F))) (Base6.trans meet nest pullF (carry _ _ B B (Base6.c1_of
  carry pullF pullB meet nest _ _ B F h)) (Base6.symm meet nest pullF (nest B (tri T F B) B F B)))))))) (Base6.n23
  carry pullF pullB meet nest B B (tri T F B) B B)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (pullB F B (tri B F T) (tri T F B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (pullB F B (tri B F (tri T F B)) (tri (tri T F B) F B) (Base6.symm meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry
  pullF pullB meet nest _ _ F B (Base6.c1_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF h)))
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F B (nest T T T F B)) (Base6.c1_of carry
  pullF pullB meet nest _ _ F B (Base6.n23 carry pullF pullB meet nest T T T F B)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F B (Base6.c3_of carry pullF pullB meet
  nest _ _ T T (Base6.symm meet nest pullF h))) (Base6.c1_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest T T T T T)))) (Base6.trans meet nest pullF (nest T (tri T T T) T F B)
  (Base6.n23 carry pullF pullB meet nest T (tri T T T) T F B)))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ T (tri T T T) (Base6.symm meet nest pullF h)) (Base6.trans meet
  nest pullF (Base6.n23 carry pullF pullB meet nest T T T T (tri T T T)) (Base6.c3_of carry pullF pullB meet nest _ _
  T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T T T))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (nest T T
  T T T))) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c1_of carry pullF pullB meet nest _ _ T T h)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T F B) T
  T)) (Base6.symm meet nest pullF (nest T T (tri T F B) T T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF)) B)))
  (Base6.trans meet nest pullF (nest B T (tri T T B) T T) (carry _ _ B T (Base6.n23 carry pullF pullB meet nest T T T
  B T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ B T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFTB)) T)))
  (carry _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T T T T)))) (Base6.trans meet
  nest pullF (carry _ _ B T (Base6.symm meet nest pullF (nest F T T T T))) (Base6.n23 carry pullF pullB meet nest B
  (tri F T T) T T T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
  nest _ _ B (tri F T T) h) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F T T (tri T F B))
  (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  T T T F B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _
  _ B F (Base6.symm meet nest pullF (nest T T T F B))) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.c1_of
  carry pullF pullB meet nest _ _ F B h))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest B F (tri T F B) F B)) (Base6.symm meet nest pullF (nest B F (tri T F B) F B))))))))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F T F B))
  (Base6.symm meet nest pullF (nest B F T F B))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB B
  B (tri B B B) (tri B F T) (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF F F (tri (tri B B B) B B)
  (tri (tri B F T) B B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri B F T) B B)) (carry _ _ F B (Base6.symm
  meet nest pullF (pullF F F (tri (tri F B B) B B) (tri F (tri B F T) B) (Base6.symm meet nest pullF (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (nest F B F T B))) (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F F (tri F B F) T B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F
  F (tri F B F) T B)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.symm meet
  nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB))
  F))) (nest T F (tri F F F) T B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest T F (tri F F F) T B) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F
  (nest F F F T B)) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.n23 carry pullF pullB meet nest F F F T
  B)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) B)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F B F (tri F F
  B))) (Base6.symm meet nest pullF (nest T F B F (tri F F B))))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F (tri F F B) (Base6.symm meet nest
  pullF h)) (Base6.trans meet nest pullF (nest T T T F (tri F F B)) (Base6.n23 carry pullF pullB meet nest T T T F
  (tri F F B)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.exch_of carry
  pullF pullB meet nest eTFB B)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B B))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T F (tri F F B) B))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (carry _ _ T B (Base6.exch_of carry pullF pullB meet nest eTFB B)) (Base6.trans meet nest pullF (carry _ _ T B
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B B))) (Base6.symm meet nest pullF (nest T
  F (tri F F B) B B)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B B (Base6.exch_of
  carry pullF pullB meet nest eTFB B)) (Base6.trans meet nest pullF (nest F F (tri F B B) B B) (Base6.n23 carry pullF
  pullB meet nest F F (tri F B B) B B))))))))))) (Base6.trans meet nest pullF (carry _ _ F B (nest F B B B B))
  (Base6.n23 carry pullF pullB meet nest F F (tri B B B) B B))))))))) (pullB T B (tri B B B) (tri F B F) (pullF F F
  (tri (tri B B B) T B) (tri (tri F B F) T B) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (nest B B B T B))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.n23 carry pullF pullB meet nest
  B B B T B)) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT)) B))))) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  F B B B B))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest
  pullF (nest F B B B B))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F B B) B B)))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F (tri F B B) B B))
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) B))) (nest
  T F (tri F F B) B B))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T B (Base6.n23 carry
  pullF pullB meet nest F F F B B)) (carry _ _ T B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) B)))) (Base6.trans meet nest pullF (Base6.n23
  carry pullF pullB meet nest T T F (tri F F B) B) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry
  pullF pullB meet nest F F F B B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) B))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F (tri F F B))) (Base6.symm meet nest pullF
  (nest T T T F (tri F F B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ F (tri F F B) h) (nest T F B F (tri F F B))) (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest T F B F (tri F F B)) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.exch_of carry pullF
  pullB meet nest eBFT B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
  meet nest _ _ T F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T B))) (Base6.trans meet
  nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF (nest F F F T B)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F (tri F F F) T B)))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T F (tri F F F) T B)) (Base6.c1_of carry pullF
  pullB meet nest _ _ T B (Base6.exch_of carry pullF pullB meet nest eTFB F))) (Base6.trans meet nest pullF (nest F F
  (tri F B F) T B) (Base6.n23 carry pullF pullB meet nest F F (tri F B F) T B)))))))))))))

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `TTT ~ TBF` ties `T` and `F`: `col3_TTT_TFB` at the letters renamed -/
theorem col3_TTT_TBF (h : K (tri T T T) (tri T B F)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_TTT_TFB (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eBFT
    meet nest h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF meet nest in
/-- `FTB ~ FFF` ties `T` and `F`: `col3_TTT_TFB` at the letters renamed -/
theorem col3_FTB_FFF (h : K (tri F T B) (tri F F F)) : K T F :=
  (Base6.symm meet nest pullF (col3_TTT_TFB (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eTBF meet
    nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest in
/-- `FFF ~ FBT` ties `T` and `F`: `col3_TTT_TFB` at the letters renamed -/
theorem col3_FFF_FBT (h : K (tri F F F) (tri F B T)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TTT_TFB (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eBTF meet nest h)))

include carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest in
/-- `BTF ~ BBB` ties `T` and `F`: `col3_TTT_TFB` at the letters renamed -/
theorem col3_BTF_BBB (h : K (tri B T F) (tri B B B)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_TTT_TFB (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eTFB meet nest (Base6.symm meet
    nest pullF h))))

include carry pullF pullB eFTB eTFB eTBF eFBT meet nest in
/-- `BFT ~ BBB` ties `T` and `F`: `col3_TTT_TFB` at the letters renamed, and the exchange at `F` ties `T` -/
theorem col3_BFT_BBB (h : K (tri B F T) (tri B B B)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (col3_TTT_TFB (F := F) (B :=
    T) (T := B) carry pullF pullB eTBF eFBT (RG.Any3.of_FBT_TBF_TFB_BFT carry pullF pullB meet nest eFBT eTBF eTFB)
    eTFB eFTB meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB meet nest in
/-- `TFF ~ FFF` ties `T` and `F` -/
theorem col3_TFF_FFF (h : K (tri T F F) (tri F F F)) : K T F :=
  have q1 : K (tri T F (tri F T T)) (tri F F (tri F T T)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest T F F T T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
    meet nest _ _ T T h) (Base6.glue_of carry pullF pullB meet nest F F F T T)))
  have q2 : K F T := (pullB F F F T (pullB T T (tri F F F) (tri T F F) (Base6.trans meet nest pullF (Base6.glue_of
    carry pullF pullB meet nest F F F T T) (Base6.trans meet nest pullF (Base6.symm meet nest pullF q1) (Base6.symm
    meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F F T T))))))
  (Base6.symm meet nest pullF q2)

include carry pullF pullB meet nest in
/-- `TTT ~ FTT` ties `T` and `F`: `col3_TFF_FFF` at the letters renamed -/
theorem col3_TTT_FTT (h : K (tri T T T) (tri F T T)) : K T F :=
  (Base6.symm meet nest pullF (col3_TFF_FFF (F := T) (T := F) carry pullF pullB meet nest (Base6.symm meet nest pullF
    h)))

include carry pullF pullB eBTF meet nest in
/-- `TTT ~ BTT` ties `T` and `F`: `T` and `B` by the cancellation, and the exchange at `T` ties `F` -/
theorem col3_TTT_BTT (h : K (tri T T T) (tri B T T)) : K T F :=
  (Base6.symm meet nest pullF (collapse_third_back (F := F) (B := B) (T := T) carry pullF pullB eBTF meet nest
    (Base6.symm meet nest pullF (pullB T T T B h))))

include carry pullF pullB eTBF meet nest in
/-- `TBB ~ BBB` ties `T` and `F`: `T` and `B` by the cancellation, and the exchange at `B` ties `F` -/
theorem col3_TBB_BBB (h : K (tri T B B) (tri B B B)) : K T F :=
  (meet T F B (pullB B B T B h) (collapse_third_back (F := F) (B := T) (T := B) carry pullF pullB eTBF meet nest
    (pullB B B T B h)))

include carry pullF pullB eBFT meet nest in
/-- `FFF ~ BFF` ties `T` and `F`: `F` and `B` by the cancellation, and the exchange at `F` ties `T` -/
theorem col3_FFF_BFF (h : K (tri F F F) (tri B F F)) : K T F :=
  (collapse_third_back (F := T) (B := B) (T := F) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF (pullB
    F F F B h)))

include carry pullF pullB eFBT meet nest in
/-- `FBB ~ BBB` ties `T` and `F`: `F` and `B` by the cancellation, and the exchange at `B` ties `T` -/
theorem col3_FBB_BBB (h : K (tri F B B) (tri B B B)) : K T F :=
  (meet T F B (collapse_third_back (F := T) (B := F) (T := B) carry pullF pullB eFBT meet nest (pullB B B F B h))
    (pullB B B F B h))

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF ~ BFB` ties `T` and `F` -/
theorem col3_FFF_BFB (h : K (tri F F F) (tri B F B)) : K T F :=
  (Base6.symm meet nest pullF (pullB B B F T (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF B B (tri F
  B B) (tri T B B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest B B T B B)) (Base6.trans meet nest pullF (carry _ _ B B (Base6.symm meet nest pullF
  (pullB B B (tri B F B) (tri B T B) (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullB B T (tri (tri B F
  B) B B) (tri (tri B T B) B B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (nest B T
  B B B)) (Base6.trans meet nest pullF (nest B (tri T B B) B B T) (carry _ _ B T (nest T B B B B)))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (carry _ _ B T (Base6.n23 carry pullF pullB meet nest T B B B B)) (carry _ _
  B T (Base6.exch_of carry pullF pullB meet nest eTBF B))) (Base6.trans meet nest pullF (carry _ _ B T (Base6.c3_of
  carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF h))) (Base6.n23 carry pullF pullB meet nest B B B
  (tri F F F) T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest
  _ _ B B (Base6.n23 carry pullF pullB meet nest B F F F T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ B B (Base6.exch_of carry pullF pullB meet nest eBFT T)) (Base6.c3_of carry pullF pullB meet nest
  _ _ B B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T T))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF
  (nest F F F T T))) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c1_of carry pullF pullB meet nest _ _ T T
  h))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B (tri B F B)
  T T)) (Base6.symm meet nest pullF (nest B B (tri B F B) T T)))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) B)))
  (Base6.trans meet nest pullF (nest T B (tri B B B) T T) (Base6.n23 carry pullF pullB meet nest T B (tri B B B) T
  T))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B
  (nest B B B T T)) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.n23 carry pullF pullB meet nest B B B T
  T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT)) T)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B F B (tri B B T)))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T (tri B B T) (Base6.symm meet nest pullF
  h)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri F F F) B B T))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest T (tri F F F) B B T)) (Base6.c1_of carry pullF pullB meet nest _ _ B T
  (Base6.n23 carry pullF pullB meet nest T F F F B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.exch_of carry pullF pullB meet nest eTFB B)) (Base6.c1_of
  carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B B))))
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF (nest F F
  F B B))) (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.c1_of carry pullF pullB meet nest _ _ B B
  h)))))))))))))) (Base6.n23 carry pullF pullB meet nest B B F B B)))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `TTT ~ FTF` ties `T` and `F`: `col3_FFF_BFB` at the letters renamed -/
theorem col3_TTT_FTF (h : K (tri T T T) (tri F T F)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_FFF_BFB (F := T) (B := F) (T := B) carry pullF pullB eBTF eFTB eBFT eTFB meet nest h)))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `TTT ~ BTB` ties `T` and `F`: `col3_FFF_BFB` at the letters renamed -/
theorem col3_TTT_BTB (h : K (tri T T T) (tri B T B)) : K T F :=
  (Base6.symm meet nest pullF (col3_FFF_BFB (F := T) (B := B) (T := F) carry pullF pullB eFTB eBTF eFBT eTBF meet nest
    h))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `TFT ~ FFF` ties `T` and `F`: `col3_FFF_BFB` at the letters renamed -/
theorem col3_TFT_FFF (h : K (tri T F T) (tri F F F)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (col3_FFF_BFB (F := F) (B :=
    T) (T := B) carry pullF pullB eBFT eTFB eBTF eFTB meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest in
/-- `TBT ~ BBB` ties `T` and `F`: `col3_FFF_BFB` at the letters renamed -/
theorem col3_TBT_BBB (h : K (tri T B T) (tri B B B)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_FFF_BFB (F := B) (B := T) (T := F) carry pullF pullB eFBT eTBF eFTB eBTF meet nest (Base6.symm meet nest
    pullF h))))

include carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FBF ~ BBB` ties `T` and `F`: `col3_FFF_BFB` at the letters renamed -/
theorem col3_FBF_BBB (h : K (tri F B F) (tri B B B)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_FFF_BFB (F := B) (B := F) (T := T) carry pullF pullB eTBF eFBT eTFB eBFT meet
    nest (Base6.symm meet nest pullF h)))))

include carry pullF pullB eBFT eTBF eFBT meet nest in
/-- `FFF ~ BBB` ties `T` and `F` -/
theorem col3_FFF_BBB (h : K (tri F F F) (tri B B B)) : K T F :=
  have q1 : K (tri B F (tri F F T)) (tri F F (tri F T T)) := (Base6.exch_of carry pullF pullB meet nest eBFT T)
  have q2 : K (tri F F (tri F T T)) (tri B B (tri B T T)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest F F F T T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
    meet nest _ _ T T h) (Base6.glue_of carry pullF pullB meet nest B B B T T)))
  have q3 : K (tri F B (tri B B T)) (tri B B (tri B T T)) := (Base6.exch_of carry pullF pullB meet nest eFBT T)
  have q4 : K (tri F F (tri F F T)) (tri F B (tri B B T)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F F F F T)) (Base6.trans meet nest pullF (carry _ _ F T h) (Base6.n23 carry
    pullF pullB meet nest F B B B T)))
  have q5 : K (tri F F (tri F F T)) (tri B B (tri B F T)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest F F F F T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
    meet nest _ _ F T h) (Base6.glue_of carry pullF pullB meet nest B B B F T)))
  have q6 : K (tri T B (tri B B T)) (tri B B (tri B F T)) := (Base6.exch_of carry pullF pullB meet nest eTBF T)
  have q7 : K (tri T F (tri F F T)) (tri T B (tri B B T)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest T F F F T)) (Base6.trans meet nest pullF (carry _ _ T T h) (Base6.n23 carry
    pullF pullB meet nest T B B B T)))
  have q8 : K B T := (pullB F F B T (pullB F T (tri B F F) (tri T F F) (Base6.trans meet nest pullF (Base6.glue_of
    carry pullF pullB meet nest B F F F T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF q1 q2) (Base6.symm meet nest pullF q3)) (Base6.symm meet nest pullF q4)) q5) (Base6.symm meet nest
    pullF q6)) (Base6.symm meet nest pullF q7)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest
    T F F F T))))))
  have q9 : K B F := (pullB F F B F (pullB F T (tri B F F) (tri F F F) (Base6.trans meet nest pullF (Base6.glue_of
    carry pullF pullB meet nest B F F F T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF (Base6.trans meet nest pullF q1 q2) (Base6.symm meet nest pullF q3)) (Base6.symm meet nest pullF q4))
    (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F T))))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF q8) q9)

include carry pullF pullB eFTB eTFB eBFT meet nest in
/-- `TTT ~ FFF` ties `T` and `F`: `col3_FFF_BBB` at the letters renamed -/
theorem col3_TTT_FFF (h : K (tri T T T) (tri F F F)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_FFF_BBB (F := T) (B := F) (T := B) carry pullF pullB eFTB eBFT eTFB meet nest h)))

include carry pullF pullB eFBT meet nest in
/-- `TTT ~ BBB` ties `T` and `F`: the tie in front, `[T [T T T] T] ~ [B B [B T T]]`, the exchange at `B`, and the tie
again, `[F [B B B] T] ~ [F [T T T] T]` -/
theorem col3_TTT_BBB (h : K (tri T T T) (tri B B B)) : K T F :=
  (pullB (tri T T T) T T F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T T T T T)) (Base6.trans
    meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T T h) (Base6.trans meet nest pullF (Base6.glue_of carry
    pullF pullB meet nest B B B T T) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry
    pullF pullB meet nest eFBT T)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
    pullB meet nest F B B B T)) (carry _ _ F T (Base6.symm meet nest pullF h))))))))

include carry pullF pullB eFBT meet nest in
/-- `FFT ~ BBB` ties `T` and `F` -/
theorem col3_FFT_BBB (h : K (tri F F T) (tri B B B)) : K T F :=
  have q1 : K (tri F F (tri F T T)) (tri F B (tri B B T)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F F F T T)) (Base6.trans meet nest pullF (carry _ _ F T h) (Base6.n23 carry
    pullF pullB meet nest F B B B T)))
  have q2 : K (tri F B (tri B B T)) (tri B B (tri B T T)) := (Base6.exch_of carry pullF pullB meet nest eFBT T)
  have q3 : K (tri F F (tri T T T)) (tri B B (tri B T T)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest F F T T T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
    meet nest _ _ T T h) (Base6.glue_of carry pullF pullB meet nest B B B T T)))
  have q4 : K F T := (pullB T T F T (pullF F F (tri F T T) (tri T T T) (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF q1 q2) (Base6.symm meet nest pullF q3))))
  (Base6.symm meet nest pullF q4)

include carry pullF pullB eFTB eTFB meet nest in
/-- `TTT ~ FFB` ties `T` and `F`: `col3_FFT_BBB` at the letters renamed -/
theorem col3_TTT_FFB (h : K (tri T T T) (tri F F B)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (col3_FFT_BBB (F := F) (B :=
    T) (T := B) carry pullF pullB eFTB meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eTBF meet nest in
/-- `TTT ~ BBF` ties `T` and `F`: `col3_FFT_BBB` at the letters renamed, and the exchange at `B` ties `T` -/
theorem col3_TTT_BBF (h : K (tri T T T) (tri B B F)) : K T F :=
  (meet T F B (MetaClose.collapse_third (F := F) (B := T) (T := B) carry pullF pullB meet nest eTBF (col3_FFT_BBB (F
    := B) (B := T) (T := F) carry pullF pullB eBTF meet nest (Base6.symm meet nest pullF h))) (col3_FFT_BBB (F := B)
    (B := T) (T := F) carry pullF pullB eBTF meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eTBF meet nest in
/-- `TTF ~ BBB` ties `T` and `F`: `col3_FFT_BBB` at the letters renamed -/
theorem col3_TTF_BBB (h : K (tri T T F) (tri B B B)) : K T F :=
  (Base6.symm meet nest pullF (col3_FFT_BBB (F := T) (B := B) (T := F) carry pullF pullB eTBF meet nest h))

include carry pullF pullB eFTB eTFB meet nest in
/-- `TTB ~ FFF` ties `T` and `F`: `col3_FFT_BBB` at the letters renamed -/
theorem col3_TTB_FFF (h : K (tri T T B) (tri F F F)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_FFT_BBB (F := T) (B := F) (T := B) carry pullF pullB eTFB meet nest h)))

include carry pullF pullB eBFT eFBT meet nest in
/-- `FFF ~ BBT` ties `T` and `F`: `col3_FFT_BBB` at the letters renamed, and the exchange at `B` ties `F` -/
theorem col3_FFF_BBT (h : K (tri F F F) (tri B B T)) : K T F :=
  (meet T F B (col3_FFT_BBB (F := B) (B := F) (T := T) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    h)) (MetaClose.collapse_third (F := T) (B := F) (T := B) carry pullF pullB meet nest eFBT (col3_FFT_BBB (F := B)
    (B := F) (T := T) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF h))))

include carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest in
/-- `TFB ~ BBB` ties `T` and `F` -/
theorem col3_TFB_BBB (h : K (tri T F B) (tri B B B)) : K T F :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB B F B T (Base6.symm meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB F F (tri B F T) (tri T B F)
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB F B (tri B F (tri T F
  F)) (tri (tri T B F) F F) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F B (nest T B
  F F F)) (Base6.trans meet nest pullF (nest T (tri B F F) F F B) (carry _ _ T B (nest B F F F F)))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (carry _ _ T B (Base6.n23 carry pullF pullB meet nest B F F F F)) (carry _ _
  T B (Base6.exch_of carry pullF pullB meet nest eBFT F))) (Base6.trans meet nest pullF (carry _ _ T B (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T F))) (carry _ _ T B (Base6.symm meet nest pullF (nest
  F F F T F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23
  carry pullF pullB meet nest T (tri F F F) T F B) (Base6.c3_of carry pullF pullB meet nest _ _ T (tri F F F) h))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri F F F) B B
  B)) (Base6.symm meet nest pullF (nest T (tri F F F) B B B)))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.c1_of carry pullF pullB meet nest _ _ B B (Base6.n23 carry pullF pullB meet nest T F F F B))
  (Base6.c1_of carry pullF pullB meet nest _ _ B B (Base6.exch_of carry pullF pullB meet nest eTFB B))) (Base6.trans
  meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F F F B B))) (Base6.c1_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (nest F F
  F B B))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri F F
  F) B B B B) (Base6.trans meet nest pullF (carry _ _ (tri F F F) B (Base6.symm meet nest pullF h)) (Base6.symm meet
  nest pullF (nest (tri F F F) T F B B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of
  carry pullF pullB meet nest _ _ B B (nest F F F T F)) (Base6.c1_of carry pullF pullB meet nest _ _ B B (Base6.n23
  carry pullF pullB meet nest F F F T F))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B
  B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm
  meet nest pullF eBFT)) F))) (nest B F (tri F F F) B B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F (tri F F F) B B) (Base6.c3_of carry pullF
  pullB meet nest _ _ B F (nest F F F B B))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _
  B F (Base6.n23 carry pullF pullB meet nest F F F B B)) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.symm
  meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF
  eTFB)) B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _
  B F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F F B))) (Base6.c3_of carry pullF pullB
  meet nest _ _ B F (Base6.symm meet nest pullF (nest T F F F B)))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest B F (tri T F F) F B)) (Base6.symm meet nest pullF (nest B F (tri T F F)
  F B)))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F T
  F F)) (Base6.symm meet nest pullF (nest B F T F F))))))) (pullB F F (tri B F T) (tri T T T) (Base6.trans meet nest
  pullF (pullB F T (tri (tri B F T) F F) (tri T T (tri T F F)) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F T
  (nest B F T F F)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.n23 carry
  pullF pullB meet nest B F T F F)) (nest B F (tri T F F) F T))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.n23 carry pullF pullB meet nest B F (tri T F F) F T) (Base6.c3_of carry pullF pullB meet nest _ _ B F
  (nest T F F F T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.n23 carry
  pullF pullB meet nest T F F F T)) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.exch_of carry pullF pullB
  meet nest eTFB T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  F F F B T))) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.symm meet nest pullF (nest F F F B T))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F (tri F F F) B
  T)) (Base6.symm meet nest pullF (nest B F (tri F F F) B T)))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.exch_of carry pullF pullB meet nest eBFT F))
  (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  F F F T F)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest
  pullF (nest F F F T F))) (nest (tri F F F) T F B T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ (tri F F F) T h) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest (tri F F F) B B B T)) (Base6.c1_of carry pullF pullB meet nest _ _ B T (nest F F F B B)))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.n23 carry pullF
  pullB meet nest F F F B B)) (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) B))))
  (Base6.trans meet nest pullF (nest T F (tri F F B) B T) (carry _ _ T T (Base6.n23 carry pullF pullB meet nest F F F
  B B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T T
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eTFB)) B))) (Base6.n23 carry pullF pullB meet nest T T F (tri F F B) T)) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest F F F B T)) (Base6.c3_of
  carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) T))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest T F F F T))) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (nest T F F F
  T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T F
  F) F T)) (Base6.symm meet nest pullF (nest T T (tri T F F) F T)))))))) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest T T T F F)) (Base6.symm meet nest pullF (nest T T T F F))))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB F F (tri F T F) (tri T T T) (Base6.symm meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullF B B (tri F (tri T F F) F) (tri (tri T T T) F
  F) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest B B (tri T T T) F F)) (Base6.trans meet nest pullF (carry _ _ B F (Base6.symm meet nest pullF (pullB F T
  (tri B F (tri T F F)) (tri B (tri T T T) F) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _
  _ F T (Base6.n23 carry pullF pullB meet nest B T T T F)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
  meet nest _ _ F T (Base6.exch_of carry pullF pullB meet nest eBTF F)) (nest T T (tri T F F) F T))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T F F) F T) (Base6.c3_of
  carry pullF pullB meet nest _ _ T T (nest T F F F T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
  meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest T F F F T)) (Base6.c3_of carry pullF pullB meet nest _ _ T
  T (Base6.exch_of carry pullF pullB meet nest eTFB T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F F F B T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F
  (tri F F B) T))) (Base6.trans meet nest pullF (carry _ _ T T (Base6.exch_of carry pullF pullB meet nest eTFB B))
  (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B B))))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T F (tri F F B) B T)) (Base6.c1_of carry
  pullF pullB meet nest _ _ B T (Base6.exch_of carry pullF pullB meet nest eTFB B))) (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  F F F B B))) (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF (nest F F F B B)))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri F F F) B B B T)
  (Base6.trans meet nest pullF (carry _ _ (tri F F F) T (Base6.symm meet nest pullF h)) (Base6.symm meet nest pullF
  (nest (tri F F F) T F B T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ B T (nest F F F T F)) (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.n23 carry pullF
  pullB meet nest F F F T F))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eBFT)) F))) (nest B F (tri F F F) B T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F (tri F F F) B T) (Base6.c3_of carry pullF
  pullB meet nest _ _ B F (nest F F F B T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _
  B F (Base6.n23 carry pullF pullB meet nest F F F B T)) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.symm
  meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF
  eTFB)) T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _
  B F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F F T))) (Base6.c3_of carry pullF pullB
  meet nest _ _ B F (Base6.symm meet nest pullF (nest T F F F T)))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest B F (tri T F F) F T)) (Base6.symm meet nest pullF (nest B F (tri T F F)
  F T))))))))))) (Base6.n23 carry pullF pullB meet nest B B F (tri T F F) F)))))) (Base6.symm meet nest pullF (nest F
  T F F F)))))) (Base6.symm meet nest pullF (pullF B B (tri B B F) (tri F T F) (Base6.symm meet nest pullF (Base6.symm
  meet nest pullF (pullF F B (tri B B (tri B B F)) (tri B B (tri F T F)) (Base6.symm meet nest pullF (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F
  B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B F T F))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F B B (tri B F T) F))) (Base6.trans meet nest pullF (carry _ _ F F
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eTBF)) T))) (Base6.n23 carry pullF pullB meet nest F T B (tri B B T) F))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.n23 carry pullF pullB meet nest
  B B B T F)) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT)) F)))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T F B (tri B B F))) (Base6.trans meet nest
  pullF (carry _ _ F (tri B B F) h) (Base6.n23 carry pullF pullB meet nest F B B B (tri B B F))))))))))))))))) (pullB
  B F B F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (pullF B B (tri B B F) (tri F T F) (Base6.trans
  meet nest pullF (pullF F B (tri B B (tri B B F)) (tri B (tri B F T) F) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B
  B B (tri B B F))) (carry _ _ F (tri B B F) (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF (Base6.n23
  carry pullF pullB meet nest F T F B (tri B B F)) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.exch_of
  carry pullF pullB meet nest eFBT F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B T F)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T B (tri B B T) F))) (Base6.trans meet nest
  pullF (carry _ _ F F (Base6.exch_of carry pullF pullB meet nest eTBF T)) (Base6.n23 carry pullF pullB meet nest F B
  B (tri B F T) F))))) (Base6.n23 carry pullF pullB meet nest B B F T F))) (pullB F F (tri F T F) (tri T T T)
  (Base6.trans meet nest pullF (pullF B B (tri (tri F T F) F F) (tri T (tri T T F) F) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B (tri F T F) F F)) (Base6.trans meet nest
  pullF (carry _ _ B F (pullB F T (tri B (tri F T F) F) (tri B T (tri T T F)) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ F T (Base6.n23 carry pullF pullB meet nest B F T F F)) (Base6.trans meet nest pullF (nest B F
  (tri T F F) F T) (Base6.n23 carry pullF pullB meet nest B F (tri T F F) F T))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B F (nest T F F F T)) (Base6.c3_of carry
  pullF pullB meet nest _ _ B F (Base6.n23 carry pullF pullB meet nest T F F F T))) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.exch_of carry pullF pullB meet nest eTFB T)) (Base6.c3_of
  carry pullF pullB meet nest _ _ B F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B
  T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ B F (Base6.symm meet nest pullF (nest F F F B T))) (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest B F (tri F F F) B T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B
  F (tri F F F) B T)) (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.exch_of carry pullF pullB meet nest eBFT
  F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T F))) (Base6.c1_of carry pullF pullB meet
  nest _ _ B T (Base6.symm meet nest pullF (nest F F F T F)))) (Base6.trans meet nest pullF (nest (tri F F F) T F B T)
  (carry _ _ (tri F F F) T h))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest (tri F F F) B B B T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ B T (nest F F F B B)) (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.n23 carry pullF
  pullB meet nest F F F B B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ B T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eTFB)) B))) (nest T F (tri F F B) B T)) (Base6.trans meet nest pullF (carry _ _ T
  T (Base6.n23 carry pullF pullB meet nest F F F B B)) (carry _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry
  pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) B)))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F (tri F
  F B) T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest F F F B T)))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) T)))
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  T F F F T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _
  _ T T (Base6.symm meet nest pullF (nest T F F F T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest T T (tri T F F) F T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T T (tri T F F) F T))
  (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF)) F)))))))))) (Base6.n23 carry pullF pullB meet
  nest B B T (tri T T F) F)))) (Base6.symm meet nest pullF (nest T T T F F))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (pullB F F (tri B F T) (tri T T T) (Base6.symm meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (pullB F T (tri B F (tri T F F)) (tri (tri T T T) F F) (Base6.symm meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ F T (nest T T T F F)) (Base6.trans meet nest pullF (Base6.c1_of carry
  pullF pullB meet nest _ _ F T (Base6.n23 carry pullF pullB meet nest T T T F F)) (nest T T (tri T F F) F T)))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T F F) F
  T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (nest T F F F T))) (Base6.trans meet nest pullF (Base6.c3_of
  carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest T F F F T)) (Base6.c3_of carry pullF
  pullB meet nest _ _ T T (Base6.exch_of carry pullF pullB meet nest eTFB T))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B T))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T F (tri F F B) T))) (Base6.trans meet nest pullF (carry _ _ T T
  (Base6.exch_of carry pullF pullB meet nest eTFB B)) (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest F F F B B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (nest T F (tri F F B) B T)) (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.exch_of carry pullF pullB
  meet nest eTFB B))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F F F B B))) (Base6.c1_of carry pullF pullB meet nest _ _ B T
  (Base6.symm meet nest pullF (nest F F F B B))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest (tri F F F) B B B T) (Base6.trans meet nest pullF (carry _ _ (tri F F F) T
  (Base6.symm meet nest pullF h)) (Base6.symm meet nest pullF (nest (tri F F F) T F B T)))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (nest F F F T F)) (Base6.c1_of
  carry pullF pullB meet nest _ _ B T (Base6.n23 carry pullF pullB meet nest F F F T F))) (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) F))) (nest B F (tri F F F) B T)))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F
  (tri F F F) B T) (Base6.c3_of carry pullF pullB meet nest _ _ B F (nest F F F B T))) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.n23 carry pullF pullB meet nest F F F B T)) (Base6.c3_of
  carry pullF pullB meet nest _ _ B F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) T))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest T F F F T))) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.symm meet nest pullF (nest T F F F
  T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F (tri T F
  F) F T)) (Base6.symm meet nest pullF (nest B F (tri T F F) F T)))))))))) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest B F T F F)) (Base6.symm meet nest pullF (nest B F T F
  F))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB B B (tri B B B) (tri B F T) (Base6.symm
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullF B B (tri B (tri B B B) B) (tri (tri
  B F T) B B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest B B (tri B F T) B B)) (Base6.trans meet nest pullF (carry _ _ B B (Base6.symm meet nest pullF
  (pullF F B (tri B B (tri B B B)) (tri B (tri B F T) B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F B B (tri B F T) B)) (carry _ _ F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) T)))) (Base6.trans meet nest pullF (Base6.n23
  carry pullF pullB meet nest F T B (tri B B T) B) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.n23 carry
  pullF pullB meet nest B B B T B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm
  meet nest pullF (Base6.symm meet nest pullF eFBT)) B))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F T F B (tri B B B)))) (Base6.trans meet nest pullF (carry _ _ F (tri B B B) h) (Base6.n23 carry pullF
  pullB meet nest F B B B (tri B B B))))))))) (Base6.n23 carry pullF pullB meet nest B B B (tri B B B) B))))))
  (Base6.symm meet nest pullF (nest B B B B B)))))) (pullB T T (tri B B B) (tri F B F) (pullF T T (tri (tri B B B) T
  T) (tri (tri F B F) T T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri B B B) T T)) (carry _ _ T T (Base6.n23
  carry pullF pullB meet nest T B B B T))) (Base6.trans meet nest pullF (carry _ _ T T (Base6.exch_of carry pullF
  pullB meet nest eTBF T)) (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B F
  T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (nest B
  B B F T))) (carry _ _ T T (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF h))))
  (Base6.trans meet nest pullF (carry _ _ T T (nest T F B F T)) (Base6.n23 carry pullF pullB meet nest T T (tri F B F)
  T T)))))))))))

include carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest in
/-- `TTT ~ FBT` ties `T` and `F`: `col3_TFB_BBB` at the letters renamed -/
theorem col3_TTT_FBT (h : K (tri T T T) (tri F B T)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TFB_BBB (F := B) (B := T) (T := F) carry pullF pullB eTFB eFBT eTBF eFTB eBTF meet nest (Base6.symm meet
    nest pullF h))))

include carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest in
/-- `TTT ~ BFT` ties `T` and `F`: `col3_TFB_BBB` at the letters renamed, and the exchange at `F` ties `T` -/
theorem col3_TTT_BFT (h : K (tri T T T) (tri B F T)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (col3_TFB_BBB (F := F) (B :=
    T) (T := B) carry pullF pullB eTBF (RG.Any3.of_FBT_TBF_TFB_BFT carry pullF pullB meet nest eFBT eTBF eTFB) eTFB
    eBTF eFTB meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TBF ~ FFF` ties `T` and `F`: `col3_TFB_BBB` at the letters renamed -/
theorem col3_TBF_FFF (h : K (tri T B F) (tri F F F)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_TFB_BBB (F := B) (B := F) (T := T) carry pullF pullB eFTB eTBF eFBT eTFB eBFT
    meet nest h))))

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `FTB ~ BBB` ties `T` and `F`: `col3_TFB_BBB` at the letters renamed -/
theorem col3_FTB_BBB (h : K (tri F T B) (tri B B B)) : K T F :=
  (Base6.symm meet nest pullF (col3_TFB_BBB (F := T) (B := B) (T := F) carry pullF pullB eBFT eFTB eBTF eFBT eTBF meet
    nest h))

include carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF ~ BTF` ties `T` and `F`: `col3_TFB_BBB` at the letters renamed, and the exchange at `T` ties `F` -/
theorem col3_FFF_BTF (h : K (tri F F F) (tri B T F)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_TFB_BBB (F := T) (B := F) (T := B) carry pullF pullB eFBT (RG.Any3.of_FBT_TBF_TFB_BTF carry pullF pullB meet
    nest eFBT eTBF eTFB) eFTB eBFT eTFB meet nest (Base6.symm meet nest pullF h))))

include carry pullF pullB eFBT meet nest in
/-- `FTT ~ BBB` ties `T` and `F` -/
theorem col3_FTT_BBB (h : K (tri F T T) (tri B B B)) : K T F :=
  have q1 : K (tri F F (tri T T T)) (tri F B (tri B B T)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F F T T T)) (Base6.trans meet nest pullF (carry _ _ F T h) (Base6.n23 carry
    pullF pullB meet nest F B B B T)))
  have q2 : K (tri F B (tri B B T)) (tri B B (tri B T T)) := (Base6.exch_of carry pullF pullB meet nest eFBT T)
  have q3 : K (tri F T (tri T T T)) (tri B B (tri B T T)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest F T T T T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
    meet nest _ _ T T h) (Base6.glue_of carry pullF pullB meet nest B B B T T)))
  have q4 : K F T := (pullB T T F T (pullF F F (tri F T T) (tri T T T) (Base6.trans meet nest pullF (Base6.symm meet
    nest pullF (Base6.n23 carry pullF pullB meet nest F F F T T)) (Base6.trans meet nest pullF (carry _ _ F T (pullB T
    T (tri F F T) (tri F T T) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F T T T)
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF q1 q2) (Base6.symm meet
    nest pullF q3)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F T T T T)))))) (Base6.n23
    carry pullF pullB meet nest F F T T T)))))
  (Base6.symm meet nest pullF q4)

include carry pullF pullB eFTB eFBT meet nest in
/-- `TTT ~ FBB` ties `T` and `F`: `col3_FTT_BBB` at the letters renamed, and the exchange at `B` ties `T` -/
theorem col3_TTT_FBB (h : K (tri T T T) (tri F B B)) : K T F :=
  (meet T F B (collapse_third_back (F := T) (B := F) (T := B) carry pullF pullB eFBT meet nest (Base6.symm meet nest
    pullF (col3_FTT_BBB (F := F) (B := T) (T := B) carry pullF pullB eFTB meet nest (Base6.symm meet nest pullF h))))
    (Base6.symm meet nest pullF (col3_FTT_BBB (F := F) (B := T) (T := B) carry pullF pullB eFTB meet nest (Base6.symm
    meet nest pullF h))))

include carry pullF pullB eBTF eBFT meet nest in
/-- `TTT ~ BFF` ties `T` and `F`: `col3_FTT_BBB` at the letters renamed, and the exchange at `F` ties `T` -/
theorem col3_TTT_BFF (h : K (tri T T T) (tri B F F)) : K T F :=
  (collapse_third_back (F := T) (B := B) (T := F) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    (col3_FTT_BBB (F := B) (B := T) (T := F) carry pullF pullB eBTF meet nest (Base6.symm meet nest pullF h))))

include carry pullF pullB eTBF meet nest in
/-- `TFF ~ BBB` ties `T` and `F`: `col3_FTT_BBB` at the letters renamed -/
theorem col3_TFF_BBB (h : K (tri T F F) (tri B B B)) : K T F :=
  (Base6.symm meet nest pullF (col3_FTT_BBB (F := T) (B := B) (T := F) carry pullF pullB eTBF meet nest h))

include carry pullF pullB eTFB eTBF meet nest in
/-- `TBB ~ FFF` ties `T` and `F`: `col3_FTT_BBB` at the letters renamed, and the exchange at `B` ties `F` -/
theorem col3_TBB_FFF (h : K (tri T B B) (tri F F F)) : K T F :=
  (meet T F B (Base6.symm meet nest pullF (col3_FTT_BBB (F := T) (B := F) (T := B) carry pullF pullB eTFB meet nest
    h)) (collapse_third_back (F := F) (B := T) (T := B) carry pullF pullB eTBF meet nest (Base6.symm meet nest pullF
    (col3_FTT_BBB (F := T) (B := F) (T := B) carry pullF pullB eTFB meet nest h))))

include carry pullF pullB eBFT eTBF meet nest in
/-- `FFF ~ BTT` ties `T` and `F`: `col3_FTT_BBB` at the letters renamed, and the exchange at `B` ties `F` -/
theorem col3_FFF_BTT (h : K (tri F F F) (tri B T T)) : K T F :=
  (meet T F B (col3_FTT_BBB (F := B) (B := F) (T := T) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    h)) (collapse_third_back (F := F) (B := T) (T := B) carry pullF pullB eTBF meet nest (col3_FTT_BBB (F := B) (B :=
    F) (T := T) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF h))))

include carry pullF pullB eTBF eFBT meet nest in
/-- `BBT ~ BBF` ties `T` and `F` -/
theorem col3_BBT_BBF (h : K (tri B B T) (tri B B F)) : K T F :=
  have q1 : K (tri F B (tri B B F)) (tri B B (tri B T F)) := (Base6.exch_of carry pullF pullB meet nest eFBT F)
  have q2 : K (tri B B (tri B T F)) (tri B B (tri B F F)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest B B B T F)) (Base6.trans meet nest pullF (carry _ _ B F h) (Base6.n23 carry
    pullF pullB meet nest B B B F F)))
  have q3 : K (tri T B (tri B B F)) (tri B B (tri B F F)) := (Base6.exch_of carry pullF pullB meet nest eTBF F)
  have q4 : K F T := (pullB B B F T (pullB B F (tri F B B) (tri T B B) (Base6.trans meet nest pullF (Base6.glue_of
    carry pullF pullB meet nest F B B B F) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF q1 q2) (Base6.symm meet nest pullF q3)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB
    meet nest T B B B F))))))
  (Base6.symm meet nest pullF q4)

include carry pullF pullB eBFT meet nest in
/-- `TTF ~ TTB` ties `T` and `F`: `F` and `B` by the cancellation, and the exchange at `F` ties `T` -/
theorem col3_TTF_TTB (h : K (tri T T F) (tri T T B)) : K T F :=
  (collapse_third_back (F := T) (B := B) (T := F) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF (pullF
    T T F B h)))

include carry pullF pullB eBTF meet nest in
/-- `FFT ~ FFB` ties `T` and `F`: `T` and `B` by the cancellation, and the exchange at `T` ties `F` -/
theorem col3_FFT_FFB (h : K (tri F F T) (tri F F B)) : K T F :=
  (Base6.symm meet nest pullF (collapse_third_back (F := F) (B := B) (T := T) carry pullF pullB eBTF meet nest
    (Base6.symm meet nest pullF (pullF F F T B h))))

include carry pullF pullB eTBF meet nest in
/-- `BFB ~ BBF` ties `T` and `F` -/
theorem col3_BFB_BBF (h : K (tri B F B) (tri B B F)) : K T F :=
  (Base6.symm meet nest pullF (pullB B B F T (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF B B (tri F
  B B) (tri T B B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest B B T B B)) (Base6.trans meet nest pullF (carry _ _ B B (Base6.symm meet nest pullF
  (pullB B B (tri B F B) (tri B T B) (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullB F F (tri (tri B F
  B) B B) (tri (tri B T B) B B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F F (nest B T B B B)) (Base6.trans meet
  nest pullF (nest B (tri T B B) B F F) (carry _ _ B F (nest T B B B F)))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (carry _ _ B F (Base6.n23 carry pullF pullB meet nest T B B B F)) (carry _ _ B F (Base6.exch_of
  carry pullF pullB meet nest eTBF F))) (Base6.trans meet nest pullF (carry _ _ B F (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B B F F))) (carry _ _ B F (carry _ _ B F (Base6.symm meet nest pullF
  h)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ B F (Base6.symm meet nest pullF (nest B
  B F B F))) (Base6.trans meet nest pullF (carry _ _ B F (Base6.c1_of carry pullF pullB meet nest _ _ B F (Base6.symm
  meet nest pullF h))) (carry _ _ B F (nest B F B B F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (carry _ _ B F (Base6.n23 carry pullF pullB meet nest B F B B F)) (Base6.symm meet nest pullF (nest B B F (tri B B
  F) F))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ (tri B B F) F (Base6.symm meet
  nest pullF h)) (Base6.symm meet nest pullF (nest (tri B F B) B B F F))))))))))))) (Base6.n23 carry pullF pullB meet
  nest B B F B B)))))))))

include carry pullF pullB eBTF eTFB meet nest in
/-- `TTF ~ TFT` ties `T` and `F`: `col3_BFB_BBF` at the letters renamed -/
theorem col3_TTF_TFT (h : K (tri T T F) (tri T F T)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (col3_BFB_BBF (F := F) (B :=
    T) (T := B) carry pullF pullB eBTF meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eFTB eTBF meet nest in
/-- `TTB ~ TBT` ties `T` and `F`: `col3_BFB_BBF` at the letters renamed, and the exchange at `B` ties `T` -/
theorem col3_TTB_TBT (h : K (tri T T B) (tri T B T)) : K T F :=
  (meet T F B (MetaClose.collapse_third (F := F) (B := T) (T := B) carry pullF pullB meet nest eTBF (col3_BFB_BBF (F
    := B) (B := T) (T := F) carry pullF pullB eFTB meet nest (Base6.symm meet nest pullF h))) (col3_BFB_BBF (F := B)
    (B := T) (T := F) carry pullF pullB eFTB meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eFTB eBFT meet nest in
/-- `FTF ~ FFT` ties `T` and `F`: `col3_BFB_BBF` at the letters renamed -/
theorem col3_FTF_FFT (h : K (tri F T F) (tri F F T)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_BFB_BBF (F := T) (B := F) (T := B) carry pullF pullB eBFT meet nest h)))

include carry pullF pullB eTFB eFBT meet nest in
/-- `FFB ~ FBF` ties `T` and `F`: `col3_BFB_BBF` at the letters renamed, and the exchange at `B` ties `F` -/
theorem col3_FFB_FBF (h : K (tri F F B) (tri F B F)) : K T F :=
  (meet T F B (col3_BFB_BBF (F := B) (B := F) (T := T) carry pullF pullB eTFB meet nest (Base6.symm meet nest pullF
    h)) (MetaClose.collapse_third (F := T) (B := F) (T := B) carry pullF pullB meet nest eFBT (col3_BFB_BBF (F := B)
    (B := F) (T := T) carry pullF pullB eTFB meet nest (Base6.symm meet nest pullF h))))

include carry pullF pullB eFBT meet nest in
/-- `BTB ~ BBT` ties `T` and `F`: `col3_BFB_BBF` at the letters renamed -/
theorem col3_BTB_BBT (h : K (tri B T B) (tri B B T)) : K T F :=
  (Base6.symm meet nest pullF (col3_BFB_BBF (F := T) (B := B) (T := F) carry pullF pullB eFBT meet nest h))

include carry pullF pullB meet nest in
/-- `TTF ~ TFF` ties `T` and `F` -/
theorem col3_TTF_TFF (h : K (tri T T F) (tri T F F)) : K T F :=
  have q1 : K (tri T T (tri F F T)) (tri T F (tri F F T)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest T T F F T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
    meet nest _ _ F T h) (Base6.glue_of carry pullF pullB meet nest T F F F T)))
  have q2 : K F T := (pullB F F F T (pullF T T (tri F F F) (tri T F F) (Base6.trans meet nest pullF (Base6.symm meet
    nest pullF (Base6.n23 carry pullF pullB meet nest T T F F F)) (Base6.trans meet nest pullF (carry _ _ T F (pullB F
    T (tri T F F) (tri T T F) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F F F T)
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF q1) (Base6.symm meet nest pullF (Base6.glue_of carry
    pullF pullB meet nest T T F F T)))))) (Base6.n23 carry pullF pullB meet nest T T T F F)))))
  (Base6.symm meet nest pullF q2)

include carry pullF pullB eFTB meet nest in
/-- `TTB ~ TBB` ties `T` and `F`: `col3_TTF_TFF` at the letters renamed -/
theorem col3_TTB_TBB (h : K (tri T T B) (tri T B B)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_TTF_TFF (F := B) (T := T) carry pullF pullB meet nest h))))

include carry pullF pullB meet nest in
/-- `FTT ~ FFT` ties `T` and `F`: `col3_TTF_TFF` at the letters renamed -/
theorem col3_FTT_FFT (h : K (tri F T T) (tri F F T)) : K T F :=
  (Base6.symm meet nest pullF (col3_TTF_TFF (F := T) (T := F) carry pullF pullB meet nest (Base6.symm meet nest pullF
    h)))

include carry pullF pullB eTFB meet nest in
/-- `FFB ~ FBB` ties `T` and `F`: `col3_TTF_TFF` at the letters renamed -/
theorem col3_FFB_FBB (h : K (tri F F B) (tri F B B)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TTF_TFF (F := B) (T := F) carry pullF pullB meet nest h)))

include carry pullF pullB eFBT meet nest in
/-- `BTT ~ BBT` ties `T` and `F`: `T` and `B` by the cancellation, and the exchange at `B` ties `F` -/
theorem col3_BTT_BBT (h : K (tri B T T) (tri B B T)) : K T F :=
  (meet T F B (MetaClose.mp carry pullF pullB meet nest B T T B h) (MetaClose.collapse_third (F := T) (B := F) (T :=
    B) carry pullF pullB meet nest eFBT (MetaClose.mp carry pullF pullB meet nest B T T B h)))

include carry pullF pullB eTBF meet nest in
/-- `BFF ~ BBF` ties `T` and `F`: `F` and `B` by the cancellation, and the exchange at `B` ties `T` -/
theorem col3_BFF_BBF (h : K (tri B F F) (tri B B F)) : K T F :=
  (meet T F B (MetaClose.collapse_third (F := F) (B := T) (T := B) carry pullF pullB meet nest eTBF (MetaClose.mp
    carry pullF pullB meet nest B F F B h)) (MetaClose.mp carry pullF pullB meet nest B F F B h))

include carry pullF pullB meet nest in
/-- `TTB ~ TFB` ties `T` and `F` -/
theorem col3_TTB_TFB (h : K (tri T T B) (tri T F B)) : K T F :=
  have q1 : K (tri T T (tri T B T)) (tri T T (tri F B T)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest T T T B T)) (Base6.trans meet nest pullF (carry _ _ T T h) (Base6.n23 carry
    pullF pullB meet nest T T F B T)))
  have q2 : K F T := (pullB B T F T (pullF T T (tri F B T) (tri T B T) (Base6.symm meet nest pullF q1)))
  (Base6.symm meet nest pullF q2)

include carry pullF pullB eFTB meet nest in
/-- `TTF ~ TBF` ties `T` and `F`: `col3_TTB_TFB` at the letters renamed -/
theorem col3_TTF_TBF (h : K (tri T T F) (tri T B F)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_TTB_TFB (F := B) (B := F) (T := T) carry pullF pullB meet nest h))))

include carry pullF pullB meet nest in
/-- `FTB ~ FFB` ties `T` and `F`: `col3_TTB_TFB` at the letters renamed -/
theorem col3_FTB_FFB (h : K (tri F T B) (tri F F B)) : K T F :=
  (Base6.symm meet nest pullF (col3_TTB_TFB (F := T) (B := B) (T := F) carry pullF pullB meet nest (Base6.symm meet
    nest pullF h)))

include carry pullF pullB eTFB meet nest in
/-- `FFT ~ FBT` ties `T` and `F`: `col3_TTB_TFB` at the letters renamed -/
theorem col3_FFT_FBT (h : K (tri F F T) (tri F B T)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TTB_TFB (F := B) (B := T) (T := F) carry pullF pullB meet nest h)))

include carry pullF pullB eFBT meet nest in
/-- `BTF ~ BBF` ties `T` and `F`: `T` and `B` by the cancellation, and the exchange at `B` ties `F` -/
theorem col3_BTF_BBF (h : K (tri B T F) (tri B B F)) : K T F :=
  (meet T F B (MetaClose.mp carry pullF pullB meet nest B F T B h) (MetaClose.collapse_third (F := T) (B := F) (T :=
    B) carry pullF pullB meet nest eFBT (MetaClose.mp carry pullF pullB meet nest B F T B h)))

include carry pullF pullB eTBF meet nest in
/-- `BFT ~ BBT` ties `T` and `F`: `F` and `B` by the cancellation, and the exchange at `B` ties `T` -/
theorem col3_BFT_BBT (h : K (tri B F T) (tri B B T)) : K T F :=
  (meet T F B (MetaClose.collapse_third (F := F) (B := T) (T := B) carry pullF pullB meet nest eTBF (MetaClose.mp
    carry pullF pullB meet nest B T F B h)) (MetaClose.mp carry pullF pullB meet nest B T F B h))

include carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest in
/-- `BTT ~ BBF` ties `T` and `F` -/
theorem col3_BTT_BBF (h : K (tri B T T) (tri B B F)) : K T F :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB B B B T (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF (pullB B F (tri B B B) (tri T B B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (nest T B B B F) (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest T B B B F) (Base6.exch_of carry pullF pullB meet nest eTBF F))) (Base6.trans meet nest pullF (pullF
  T F (tri B B (tri B F F)) (tri F (tri F B B) F) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B F F))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F B (tri B B F) F)) (carry _ _ T F
  (Base6.exch_of carry pullF pullB meet nest eFBT F)))) (Base6.trans meet nest pullF (carry _ _ T F (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest B B B T F))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (nest T B (tri B B T) F F)) (Base6.c1_of carry pullF pullB meet nest _ _ F F (Base6.exch_of carry pullF pullB
  meet nest eTBF T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet
  nest _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B F T))) (Base6.trans meet nest
  pullF (Base6.c1_of carry pullF pullB meet nest _ _ F F (carry _ _ B T (Base6.symm meet nest pullF h))) (nest B (tri
  B T T) T F F))) (Base6.trans meet nest pullF (carry _ _ B F (nest B T T T F)) (Base6.trans meet nest pullF (carry _
  _ B F (Base6.n23 carry pullF pullB meet nest B T T T F)) (carry _ _ B F (Base6.exch_of carry pullF pullB meet nest
  eBTF F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ B F
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F F))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest B T (tri T T F) F F)) (Base6.c1_of carry pullF pullB meet nest _ _ F F
  (Base6.exch_of carry pullF pullB meet nest eBTF F)))) (Base6.trans meet nest pullF (nest T T (tri T F F) F F)
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T F F) F F) (Base6.c3_of carry pullF
  pullB meet nest _ _ T T (nest T F F F F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of
  carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest T F F F F)) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.exch_of carry pullF pullB meet nest eTFB F)) (Base6.c3_of
  carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B
  F))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F (tri F
  F B) F)) (Base6.trans meet nest pullF (carry _ _ T F (Base6.exch_of carry pullF pullB meet nest eTFB B)) (Base6.n23
  carry pullF pullB meet nest T F F (tri F B B) F))))))) (Base6.trans meet nest pullF (pullF B F (tri F (tri F B B) F)
  (tri F (tri F T F) F) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F (tri F B B) F)) (Base6.trans meet nest
  pullF (carry _ _ B F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eTFB)) B))) (Base6.n23 carry pullF pullB meet nest B T F (tri F F B) F)))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T
  (Base6.n23 carry pullF pullB meet nest F F F B F)) (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.symm meet
  nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB))
  F)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T T F (tri F
  F F))) (Base6.symm meet nest pullF (nest B T T F (tri F F F)))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F (tri F F F) h) (Base6.trans meet nest pullF (nest B B F F
  (tri F F F)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri B F F) F F F)))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (carry _ _ B F (nest B F F F F)) (carry _ _ B F (Base6.n23 carry pullF
  pullB meet nest B F F F F))) (Base6.trans meet nest pullF (carry _ _ B F (Base6.exch_of carry pullF pullB meet nest
  eBFT F)) (Base6.n23 carry pullF pullB meet nest B F F (tri F T F) F)))))) (Base6.symm meet nest pullF (nest F F T F
  F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F F
  (Base6.symm meet nest pullF (pullB B B (tri B B F) (tri F F T) (Base6.symm meet nest pullF (Base6.symm meet nest
  pullF (pullB B F (tri (tri B B F) B B) (tri (tri F F T) B B) (Base6.symm meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry
  pullF pullB meet nest _ _ B F (nest F F T B B)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet
  nest _ _ B F (Base6.n23 carry pullF pullB meet nest F F T B B)) (nest F F (tri T B B) B F))) (Base6.trans meet nest
  pullF (Base6.n23 carry pullF pullB meet nest F F (tri T B B) B F) (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ F F (nest T B B B F)) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.n23 carry
  pullF pullB meet nest T B B B F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ F F (Base6.exch_of carry pullF pullB meet nest eTBF F)) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  B B B F F))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri B B F) F)))) (Base6.trans
  meet nest pullF (carry _ _ F F (Base6.exch_of carry pullF pullB meet nest eFBT F)) (Base6.trans meet nest pullF
  (carry _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B T F))) (Base6.symm meet nest
  pullF (nest F B (tri B B T) F F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F F (Base6.exch_of carry pullF pullB meet nest eFBT T))
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet
  nest _ _ B B h)) (nest B B (tri B B F) F F))) (Base6.trans meet nest pullF (carry _ _ B F (Base6.n23 carry pullF
  pullB meet nest B B B F F)) (Base6.trans meet nest pullF (carry _ _ B F (Base6.symm meet nest pullF (Base6.exch_of
  carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) F))) (Base6.n23 carry
  pullF pullB meet nest B T B (tri B B F) F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of
  carry pullF pullB meet nest _ _ B T (Base6.n23 carry pullF pullB meet nest B B B F F)) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) F))) (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest B T T B (tri B B F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest B T T B (tri B B F))) (Base6.c1_of carry pullF pullB meet nest _ _ B (tri B B F)
  h)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B B F) B B
  B F)) (Base6.symm meet nest pullF (nest (tri B B F) B B B F)))))))))))))) (Base6.trans meet nest pullF (pullB T T
  (tri (tri B B F) F F) (tri B F (tri F F T)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of
  carry pullF pullB meet nest _ _ T T (nest B B F F F)) (Base6.trans meet nest pullF (nest B (tri B F F) F T T) (carry
  _ _ B T (nest B F F F T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ B T (Base6.n23
  carry pullF pullB meet nest B F F F T)) (carry _ _ B T (Base6.exch_of carry pullF pullB meet nest eBFT T)))
  (Base6.trans meet nest pullF (carry _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F
  T T))) (Base6.symm meet nest pullF (nest B F (tri F F T) T T)))))) (pullB T T (tri B F (tri F F T)) (tri T T (tri F
  F T)) (Base6.trans meet nest pullF (pullF B B (tri (tri B F (tri F F T)) T T) (tri T T (tri (tri F F T) T T))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (nest B F
  (tri F F T) T T)) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.n23 carry pullF pullB meet nest B F (tri F
  F T) T T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B F
  (tri (tri F F T) T T))) (Base6.trans meet nest pullF (carry _ _ B (tri (tri F F T) T T) (Base6.symm meet nest pullF
  h)) (Base6.n23 carry pullF pullB meet nest B B T T (tri (tri F F T) T T)))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri F F T) T T)) (Base6.symm meet nest pullF
  (nest T T (tri F F T) T T))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB T T (tri B B (tri B
  B F)) (tri T T (tri F F T)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (pullF T T (tri B B (tri (tri B B F) T T)) (tri (tri T T (tri F F T)) T T) (Base6.symm meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of
  carry pullF pullB meet nest _ _ T T (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T F F T)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
  meet nest _ _ T T (nest T (tri T F F) T T T)) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry
  pullF pullB meet nest T (tri T F F) T T T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest T T T (tri T F F) (tri T T T))) (Base6.trans meet nest pullF (carry _ _ T (tri T T T)
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eBTF)) F))) (Base6.n23 carry pullF pullB meet nest T B T (tri T T F) (tri T T T))))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T (tri T T F) T T T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ T B (Base6.symm meet nest pullF (nest T (tri T T F) T T T))) (Base6.c3_of carry pullF pullB meet
  nest _ _ T B (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest T T T F T)))))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.c1_of carry pullF pullB meet
  nest _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF
  (Base6.symm meet nest pullF eBTF)) T)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T
  B (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest B T T T T)))) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.c1_of carry pullF pullB meet nest _ _ T T
  (Base6.symm meet nest pullF (nest B T T T T)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.c1_of carry pullF pullB meet
  nest _ _ T T (Base6.c1_of carry pullF pullB meet nest _ _ T T h))) (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ T B (nest (tri B B F) T T T T)) (Base6.c3_of carry pullF pullB meet nest _ _ T B
  (Base6.n23 carry pullF pullB meet nest (tri B B F) T T T T)))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest T B (tri B B F) T (tri T T T))) (Base6.trans meet nest pullF (carry _ _
  T (tri T T T) (Base6.n23 carry pullF pullB meet nest B B B F T)) (carry _ _ T (tri T T T) (Base6.symm meet nest
  pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF))
  T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T (tri T T T) (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest T B B B T))) (Base6.trans meet nest pullF (carry _ _ T (tri T T T)
  (Base6.symm meet nest pullF (nest T B B B T))) (Base6.n23 carry pullF pullB meet nest T (tri T B B) B T (tri T T
  T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T (tri
  T B B) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T T T T))) (Base6.c3_of carry pullF
  pullB meet nest _ _ T (tri T B B) (Base6.symm meet nest pullF (nest B T T T T)))) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T (tri T B B) (Base6.c1_of carry pullF pullB meet nest _ _ T T h))
  (Base6.n23 carry pullF pullB meet nest T T B B (tri (tri B B F) T T)))))))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B (tri B B F) T T)) (Base6.symm meet nest pullF
  (nest B B (tri B B F) T T))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest B B B B F)) (Base6.symm meet nest pullF (nest B B B B F)))))))))))) (pullB B B B F (pullB B F (tri B
  B B) (tri F B B) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (pullB T T (tri (tri B B B) B F) (tri T
  (tri T F F) T) (Base6.trans meet nest pullF (pullF T T (tri (tri (tri B B B) B F) T T) (tri T (tri T F F) (tri T T
  T)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c1_of carry pullF pullB meet nest _ _ T T (nest B B B
  B F))) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.n23
  carry pullF pullB meet nest B B B B F)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _
  T T (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm
  meet nest pullF h)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c1_of
  carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B T T))))
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (nest B (tri B B T) T T T))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest
  B (tri B B T) T T T)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest T T B (tri B B T) (tri T T T))) (carry _ _ T (tri T T T) (Base6.exch_of carry pullF pullB meet nest eTBF T))))
  (Base6.trans meet nest pullF (carry _ _ T (tri T T T) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest B B B F T))) (Base6.trans meet nest pullF (carry _ _ T (tri T T T) (carry _ _ B T (Base6.symm meet nest pullF
  h))) (Base6.n23 carry pullF pullB meet nest T B (tri B T T) T (tri T T T)))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B T T) T T T T))) (Base6.c3_of carry pullF
  pullB meet nest _ _ T B (Base6.symm meet nest pullF (nest (tri B T T) T T T T)))) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.c1_of carry pullF pullB meet nest _ _ T T (nest B T T T T)))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.c1_of carry pullF pullB meet
  nest _ _ T T (Base6.n23 carry pullF pullB meet nest B T T T T))) (Base6.c3_of carry pullF pullB meet nest _ _ T B
  (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.exch_of carry pullF pullB meet nest eBTF T))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B
  (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  T T T F T)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (nest T (tri T T F) T T
  T)) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.n23 carry pullF pullB meet nest T (tri T T F) T T T))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B T (tri T T F)
  (tri T T T))) (Base6.trans meet nest pullF (carry _ _ T (tri T T T) (Base6.exch_of carry pullF pullB meet nest eBTF
  F)) (Base6.n23 carry pullF pullB meet nest T T T (tri T F F) (tri T T T)))))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri T F F) T T T)) (Base6.symm meet nest pullF
  (nest T (tri T F F) T T T))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB T T (tri B F (tri F F
  T)) (tri T (tri T F F) T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (pullF B B (tri B F (tri (tri F F T) T T)) (tri (tri T (tri T F F) T) T T) (Base6.symm meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c1_of carry
  pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest T T F F T))) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ B B (nest T T (tri F F T) T T)) (Base6.c3_of carry pullF pullB meet
  nest _ _ B B (Base6.n23 carry pullF pullB meet nest T T (tri F F T) T T)))) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest B B T T (tri (tri F F T) T T))) (Base6.trans meet nest pullF
  (carry _ _ B (tri (tri F F T) T T) h) (Base6.n23 carry pullF pullB meet nest B B B F (tri (tri F F T) T T))))))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F (tri F F T) T
  T)) (Base6.symm meet nest pullF (nest B F (tri F F T) T T))))))) (Base6.symm meet nest pullF (pullB T T (tri B B
  (tri F F F)) (tri B F (tri F F T)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (nest B F (tri F F T) T T) (carry _ _ B T (Base6.n23 carry pullF pullB meet nest F F F T T))) (Base6.trans
  meet nest pullF (carry _ _ B T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm
  meet nest pullF (Base6.symm meet nest pullF eBFT)) T))) (Base6.trans meet nest pullF (carry _ _ B T (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest B F F F T))) (Base6.symm meet nest pullF (nest B B (tri F F F) T
  T)))))))))) (Base6.trans meet nest pullF (pullF B B (tri B B (tri F F F)) (tri F B (tri B B F)) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B
  B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B F F F))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B B (tri B F F) F))) (Base6.trans meet nest pullF (carry _ _ B F
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eTBF)) F))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B T B (tri B B F) F)
  (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.n23 carry pullF pullB meet nest B B B F F))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest
  pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) F)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T T B (tri B B
  F))) (Base6.symm meet nest pullF (nest B T T B (tri B B F))))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ B (tri B B F) h) (Base6.trans meet nest pullF (nest B B F B (tri B B F)) (Base6.n23 carry pullF
  pullB meet nest B B F B (tri B B F))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest F B B B F)) (Base6.symm meet nest pullF (nest F B B B F))))))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `TTF ~ TBB` ties `T` and `F`: `col3_BTT_BBF` at the letters renamed, and the exchange at `F` ties `T` -/
theorem col3_TTF_TBB (h : K (tri T T F) (tri T B B)) : K T F :=
  (collapse_third_back (F := T) (B := B) (T := F) carry pullF pullB eBFT meet nest (col3_BTT_BBF (F := F) (B := T) (T
    := B) carry pullF pullB eTBF eBFT (RG.Any3.of_BTF_FTB_TBF_TFB carry pullF pullB meet nest eBTF eFTB eTBF) eBTF
    eFTB meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest in
/-- `TTB ~ TFF` ties `T` and `F`: `col3_BTT_BBF` at the letters renamed -/
theorem col3_TTB_TFF (h : K (tri T T B) (tri T F F)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_BTT_BBF (F := B) (B := T) (T := F) carry pullF pullB eTFB eFBT eTBF eFTB eBTF meet nest (Base6.symm meet
    nest pullF h))))

include carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FTT ~ FFB` ties `T` and `F`: `col3_BTT_BBF` at the letters renamed -/
theorem col3_FTT_FFB (h : K (tri F T T) (tri F F B)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_BTT_BBF (F := B) (B := F) (T := T) carry pullF pullB eFTB eTBF eFBT eTFB eBFT
    meet nest h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest in
/-- `FFT ~ FBB` ties `T` and `F`: `col3_BTT_BBF` at the letters renamed -/
theorem col3_FFT_FBB (h : K (tri F F T) (tri F B B)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_BTT_BBF (F := T) (B := F) (T := B) carry pullF pullB eFBT eBTF eFTB eBFT eTFB meet nest (Base6.symm meet
    nest pullF h))))

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `BFF ~ BBT` ties `T` and `F`: `col3_BTT_BBF` at the letters renamed -/
theorem col3_BFF_BBT (h : K (tri B F F) (tri B B T)) : K T F :=
  (Base6.symm meet nest pullF (col3_BTT_BBF (F := T) (B := B) (T := F) carry pullF pullB eBFT eFTB eBTF eFBT eTBF meet
    nest h))

include carry pullF pullB meet nest in
/-- `TTF ~ FTF` ties `T` and `F` -/
theorem col3_TTF_FTF (h : K (tri T T F) (tri F T F)) : K T F :=
  have q1 : K (tri F T (tri T T F)) (tri F T (tri F T F)) := (Base6.c3_of carry pullF pullB meet nest _ _ F T h)
  have q2 : K (tri T T (tri F T F)) (tri F T (tri F T F)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest T T F T F)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
    meet nest _ _ T F h) (Base6.glue_of carry pullF pullB meet nest F T F T F)))
  have q3 : K (tri T T (tri T T F)) (tri T T (tri F T F)) := (Base6.c3_of carry pullF pullB meet nest _ _ T T h)
  have q4 : K F T := (pullB T T F T (pullB T F (tri F T T) (tri T T T) (Base6.trans meet nest pullF (Base6.glue_of
    carry pullF pullB meet nest F T T T F) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF q1 (Base6.symm meet nest pullF q2)) (Base6.symm meet nest pullF q3)) (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest T T T T F))))))
  (Base6.symm meet nest pullF q4)

include carry pullF pullB eBTF meet nest in
/-- `TTB ~ BTB` ties `T` and `F`: `T` and `B` by the cancellation, and the exchange at `T` ties `F` -/
theorem col3_TTB_BTB (h : K (tri T T B) (tri B T B)) : K T F :=
  (Base6.symm meet nest pullF (collapse_third_back (F := F) (B := B) (T := T) carry pullF pullB eBTF meet nest
    (Base6.symm meet nest pullF (pullB T B T B h))))

include carry pullF pullB meet nest in
/-- `TFT ~ FFT` ties `T` and `F`: `col3_TTF_FTF` at the letters renamed -/
theorem col3_TFT_FFT (h : K (tri T F T) (tri F F T)) : K T F :=
  (Base6.symm meet nest pullF (col3_TTF_FTF (F := T) (T := F) carry pullF pullB meet nest (Base6.symm meet nest pullF
    h)))

include carry pullF pullB eBTF meet nest in
/-- `TBT ~ BBT` ties `T` and `F`: `T` and `B` by the cancellation, and the exchange at `T` ties `F` -/
theorem col3_TBT_BBT (h : K (tri T B T) (tri B B T)) : K T F :=
  (Base6.symm meet nest pullF (collapse_third_back (F := F) (B := B) (T := T) carry pullF pullB eBTF meet nest
    (Base6.symm meet nest pullF (pullB B T T B h))))

include carry pullF pullB eBFT meet nest in
/-- `FFB ~ BFB` ties `T` and `F`: `F` and `B` by the cancellation, and the exchange at `F` ties `T` -/
theorem col3_FFB_BFB (h : K (tri F F B) (tri B F B)) : K T F :=
  (collapse_third_back (F := T) (B := B) (T := F) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF (pullB
    F B F B h)))

include carry pullF pullB eBFT meet nest in
/-- `FBF ~ BBF` ties `T` and `F`: `F` and `B` by the cancellation, and the exchange at `F` ties `T` -/
theorem col3_FBF_BBF (h : K (tri F B F) (tri B B F)) : K T F :=
  (collapse_third_back (F := T) (B := B) (T := F) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF (pullB
    B F F B h)))

include carry pullF pullB eTBF meet nest in
/-- `TBB ~ BBF` ties `T` and `F` -/
theorem col3_TBB_BBF (h : K (tri T B B) (tri B B F)) : K T F :=
  have q1 : K (tri T B (tri B B (tri B F F))) (tri B B (tri F B (tri B F F))) := (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T B B B (tri B F F))) (Base6.trans meet
    nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B (tri B F F) h) (Base6.glue_of carry pullF pullB meet
    nest B B F B (tri B F F))))
  have q2 : K (tri T B (tri B B (tri B F F))) (tri B B (tri B F (tri B F F))) := (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest B B B F F))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF
    pullB meet nest T B (tri B B B) F F))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F
    F (Base6.exch_of carry pullF pullB meet nest eTBF B)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
    nest B F B F F))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B F B) F F))))))
  have q3 : K (tri B T (tri B B (tri B F F))) (tri B B (tri B F (tri B F F))) := (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T B B (tri B F F))) (Base6.trans meet nest
    pullF (carry _ _ B (tri B F F) h) (Base6.n23 carry pullF pullB meet nest B B B F (tri B F F))))
  have q4 : K (tri B T (tri B B (tri B F F))) (tri B B (tri B B (tri F F F))) := (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest B B B F F))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
    nest B T B (tri B B F) F))) (Base6.trans meet nest pullF (carry _ _ B F (Base6.exch_of carry pullF pullB meet nest
    eTBF F)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B F F F))) (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest B B B (tri B F F) F))))))
  have q5 : K (tri B B (tri T B (tri B F F))) (tri B B (tri B B (tri F F F))) := (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
    nest T B B F F))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c1_of carry
    pullF pullB meet nest _ _ F F h)) (Base6.symm meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B F F F))))))
  have q6 : K F T := (pullB B B F T (pullB F F (tri F B B) (tri T B B) (Base6.trans meet nest pullF (Base6.glue_of
    carry pullF pullB meet nest F B B F F) (Base6.trans meet nest pullF (pullF B B (tri F B (tri B F F)) (tri T B (tri
    B F F)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF (Base6.symm meet nest pullF q1) q2) (Base6.symm meet nest pullF q3)) q4) (Base6.symm meet nest pullF
    q5))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T B B F F))))))
  (Base6.symm meet nest pullF q6)

include carry pullF pullB eBTF eFBT meet nest in
/-- `TTF ~ BTT` ties `T` and `F`: `col3_TBB_BBF` at the letters renamed, and the exchange at `B` ties `T` -/
theorem col3_TTF_BTT (h : K (tri T T F) (tri B T T)) : K T F :=
  (meet T F B (collapse_third_back (F := T) (B := F) (T := B) carry pullF pullB eFBT meet nest (Base6.symm meet nest
    pullF (col3_TBB_BBF (F := F) (B := T) (T := B) carry pullF pullB eBTF meet nest (Base6.symm meet nest pullF h))))
    (Base6.symm meet nest pullF (col3_TBB_BBF (F := F) (B := T) (T := B) carry pullF pullB eBTF meet nest (Base6.symm
    meet nest pullF h))))

include carry pullF pullB eFTB eBFT meet nest in
/-- `TTB ~ FTT` ties `T` and `F`: `col3_TBB_BBF` at the letters renamed, and the exchange at `F` ties `T` -/
theorem col3_TTB_FTT (h : K (tri T T B) (tri F T T)) : K T F :=
  (collapse_third_back (F := T) (B := B) (T := F) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    (col3_TBB_BBF (F := B) (B := T) (T := F) carry pullF pullB eFTB meet nest (Base6.symm meet nest pullF h))))

include carry pullF pullB eBTF eTFB meet nest in
/-- `TFF ~ FFB` ties `T` and `F`: `col3_TBB_BBF` at the letters renamed, and the exchange at `T` ties `F` -/
theorem col3_TFF_FFB (h : K (tri T F F) (tri F F B)) : K T F :=
  (Base6.symm meet nest pullF (collapse_third_back (F := F) (B := B) (T := T) carry pullF pullB eBTF meet nest
    (Base6.symm meet nest pullF (col3_TBB_BBF (F := B) (B := F) (T := T) carry pullF pullB eTFB meet nest h))))

include carry pullF pullB eBFT eTBF meet nest in
/-- `FFT ~ BFF` ties `T` and `F`: `col3_TBB_BBF` at the letters renamed, and the exchange at `B` ties `F` -/
theorem col3_FFT_BFF (h : K (tri F F T) (tri B F F)) : K T F :=
  (meet T F B (Base6.symm meet nest pullF (col3_TBB_BBF (F := T) (B := F) (T := B) carry pullF pullB eBFT meet nest
    (Base6.symm meet nest pullF h))) (collapse_third_back (F := F) (B := T) (T := B) carry pullF pullB eTBF meet nest
    (Base6.symm meet nest pullF (col3_TBB_BBF (F := T) (B := F) (T := B) carry pullF pullB eBFT meet nest (Base6.symm
    meet nest pullF h)))))

include carry pullF pullB eBTF eTFB meet nest in
/-- `FBB ~ BBT` ties `T` and `F`: the exchange at `T` twice, the tie three times, the exchange at `F` twice: `TTTFF ~
BBTTT ~ FFFBB ~ TTFFF` -/
theorem col3_FBB_BBT (h : K (tri F B B) (tri B B T)) : K T F :=
  have q1 : K (tri T T (tri T F F)) (tri (tri B B T) T T) :=
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF F))
      (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B T T T F))
      (Base6.back4_of carry pullF pullB meet nest T T T F B T T T T (Base6.symm meet nest pullF eBTF) B)))
  have q2 : K (tri (tri B B T) T T) (tri F F (tri F B B)) :=
    (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T T (Base6.symm meet nest pullF h))
      (Base6.trans meet nest pullF (nest F B B T T) (Base6.trans meet nest pullF (carry _ _ F T (Base6.symm meet nest
      pullF h)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B B T) (MetaClose.k3 carry
      pullF pullB meet nest F F (Base6.symm meet nest pullF h))))))
  have q3 : K (tri F F (tri F B B)) (tri T T (tri F F F)) :=
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB B))
      (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F F F B))
      (Base6.trans meet nest pullF (Base6.back4_of carry pullF pullB meet nest F F F B T F F F F (Base6.symm meet nest
      pullF eTFB) T) (Base6.glue_of carry pullF pullB meet nest T T F F F))))
  (pullB F F T F (pullF T T _ _ (Base6.trans meet nest pullF q1 (Base6.trans meet nest pullF q2 q3))))

include carry pullF pullB meet nest in
/-- `TFB ~ FFB` ties `T` and `F` -/
theorem col3_TFB_FFB (h : K (tri T F B) (tri F F B)) : K T F :=
  have q1 : K (tri T F (tri T F B)) (tri T F (tri F F B)) := (Base6.c3_of carry pullF pullB meet nest _ _ T F h)
  have q2 : K F T := (pullB F B F T (pullF T F (tri F F B) (tri T F B) (Base6.symm meet nest pullF q1)))
  (Base6.symm meet nest pullF q2)

include carry pullF pullB eFTB meet nest in
/-- `TTF ~ BTF` ties `T` and `F`: `col3_TFB_FFB` at the letters renamed -/
theorem col3_TTF_BTF (h : K (tri T T F) (tri B T F)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_TFB_FFB (F := T) (B := F) (T := B) carry pullF pullB meet nest (Base6.symm meet nest pullF h))))

include carry pullF pullB meet nest in
/-- `TTB ~ FTB` ties `T` and `F`: `col3_TFB_FFB` at the letters renamed -/
theorem col3_TTB_FTB (h : K (tri T T B) (tri F T B)) : K T F :=
  (Base6.symm meet nest pullF (col3_TFB_FFB (F := T) (B := B) (T := F) carry pullF pullB meet nest (Base6.symm meet
    nest pullF h)))

include carry pullF pullB eFTB meet nest in
/-- `TBF ~ BBF` ties `T` and `F`: `col3_TFB_FFB` at the letters renamed -/
theorem col3_TBF_BBF (h : K (tri T B F) (tri B B F)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_TFB_FFB (F := B) (B := F) (T := T) carry pullF pullB meet nest h))))

include carry pullF pullB eTFB meet nest in
/-- `FFT ~ BFT` ties `T` and `F`: `col3_TFB_FFB` at the letters renamed -/
theorem col3_FFT_BFT (h : K (tri F F T) (tri B F T)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (col3_TFB_FFB (F := F) (B :=
    T) (T := B) carry pullF pullB meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eTFB meet nest in
/-- `FBT ~ BBT` ties `T` and `F`: `col3_TFB_FFB` at the letters renamed -/
theorem col3_FBT_BBT (h : K (tri F B T) (tri B B T)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TFB_FFB (F := B) (B := T) (T := F) carry pullF pullB meet nest h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TBB ~ FFB` ties `T` and `F` -/
theorem col3_TBB_FFB (h : K (tri T B B) (tri F F B)) : K T F :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB B F B T (Base6.symm meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB F F (tri F F F) (tri T B F)
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB T B (tri F F (tri F F
  F)) (tri (tri T B F) F F) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T B (nest T B
  F F F)) (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.n23 carry pullF pullB meet nest T B F F F)))
  (Base6.trans meet nest pullF (nest T B (tri F F F) T B) (Base6.n23 carry pullF pullB meet nest T B (tri F F F) T
  B))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B
  (nest F F F T B)) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.n23 carry pullF pullB meet nest F F F T
  B))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) B)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B B F (tri F F B)))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T B B F (tri F F
  B))) (Base6.c1_of carry pullF pullB meet nest _ _ F (tri F F B) h)) (Base6.trans meet nest pullF (nest F F B F (tri
  F F B)) (Base6.n23 carry pullF pullB meet nest F F B F (tri F F B)))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.exch_of carry pullF pullB meet nest eBFT B))
  (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  F F F T B)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest
  pullF (nest F F F T B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest F F (tri F F F) T B)) (Base6.symm meet nest pullF (nest F F (tri F F F) T B)))))))))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F)) (Base6.symm meet nest pullF
  (nest F F F F F))))))) (Base6.symm meet nest pullF (pullB B B (tri B F B) (tri F F F) (Base6.symm meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullF T T (tri B (tri F B B) B) (tri (tri F F F) B B)
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest T T (tri F F F) B B)) (Base6.trans meet nest pullF (carry _ _ T B (Base6.symm meet nest pullF (pullB B T
  (tri T B (tri F B B)) (tri T (tri F F F) B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _
  _ B T (Base6.n23 carry pullF pullB meet nest T F F F B)) (Base6.c1_of carry pullF pullB meet nest _ _ B T
  (Base6.exch_of carry pullF pullB meet nest eTFB B))) (Base6.trans meet nest pullF (nest F F (tri F B B) B T)
  (Base6.n23 carry pullF pullB meet nest F F (tri F B B) B T))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (nest F B B B T)) (Base6.c3_of carry pullF pullB meet nest _
  _ F F (Base6.n23 carry pullF pullB meet nest F B B B T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ F F (Base6.exch_of carry pullF pullB meet nest eFBT T)) (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F F B B (tri B T T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F B B (tri B T T))) (Base6.c1_of carry pullF pullB
  meet nest _ _ B (tri B T T) (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF (nest T B B B (tri B T T))
  (Base6.n23 carry pullF pullB meet nest T B B B (tri B T T)))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
  meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT)) T))) (Base6.c3_of carry pullF pullB meet
  nest _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B B T)))) (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (nest F B B B T))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B (tri F B B) B T)) (Base6.symm
  meet nest pullF (nest T B (tri F B B) B T))))))))))) (Base6.n23 carry pullF pullB meet nest T T B (tri F B B)
  B)))))) (Base6.symm meet nest pullF (nest B F B B B))))))) (Base6.trans meet nest pullF (pullB T T (tri B F B) (tri
  B T T) (pullF B B (tri (tri B F B) T T) (tri (tri B T T) T T) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest B B (tri B F B) T T)) (Base6.trans meet nest pullF (carry _ _ B T
  (pullF F F (tri B (tri B F B) T) (tri B (tri B T T) T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F F B (tri B F B) T)) (Base6.symm meet nest pullF (nest F F B (tri B F B) T))) (Base6.trans meet nest
  pullF (Base6.c1_of carry pullF pullB meet nest _ _ (tri B F B) T (Base6.symm meet nest pullF h)) (Base6.trans meet
  nest pullF (nest T B B (tri B F B) T) (carry _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
  meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) B)))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B B
  B B))) (carry _ _ T T (Base6.symm meet nest pullF (nest T B B B B)))) (Base6.trans meet nest pullF (carry _ _ T T
  (Base6.c1_of carry pullF pullB meet nest _ _ B B h)) (Base6.trans meet nest pullF (carry _ _ T T (nest F F B B B))
  (Base6.n23 carry pullF pullB meet nest T F (tri F B B) B T))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (nest F B B B T)) (Base6.c3_of
  carry pullF pullB meet nest _ _ T F (Base6.n23 carry pullF pullB meet nest F B B B T))) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.exch_of carry pullF pullB meet nest eFBT T)) (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest B B B T T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F B (tri B B T)
  T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T T (Base6.exch_of carry pullF pullB
  meet nest eFBT T)) (Base6.symm meet nest pullF (nest T B B (tri B T T) T))) (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ (tri B T T) T h) (Base6.trans meet nest pullF (nest F F B (tri B T T)
  T) (Base6.n23 carry pullF pullB meet nest F F B (tri B T T) T)))))))) (Base6.n23 carry pullF pullB meet nest B B
  (tri B T T) T T))))) (Base6.symm meet nest pullF (pullB T T (tri B B F) (tri B T T) (Base6.symm meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullF B B (tri B (tri B F T) T) (tri (tri B T T) T T)
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest B B (tri B T T) T T)) (Base6.trans meet nest pullF (carry _ _ B T (Base6.symm meet nest pullF (pullB F T
  (tri B B (tri B F T)) (tri B (tri B T T) T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest B (tri B T T) T F T) (Base6.trans
  meet nest pullF (carry _ _ B T (nest B T T T F)) (carry _ _ B T (Base6.n23 carry pullF pullB meet nest B T T T F))))
  (Base6.trans meet nest pullF (carry _ _ B T (Base6.exch_of carry pullF pullB meet nest eBTF F)) (Base6.trans meet
  nest pullF (carry _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F F)))
  (Base6.symm meet nest pullF (nest B T (tri T T F) F T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.exch_of carry pullF pullB meet nest eBTF F)) (Base6.trans
  meet nest pullF (nest T T (tri T F F) F T) (Base6.n23 carry pullF pullB meet nest T T (tri T F F) F T)))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (nest T F
  F F T)) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest T F F F T)))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.exch_of carry pullF pullB meet
  nest eTFB T)) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F F F B T))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F (tri F F B) T)) (Base6.trans meet
  nest pullF (carry _ _ T T (Base6.exch_of carry pullF pullB meet nest eTFB B)) (carry _ _ T T (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest F F F B B))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (carry _ _ T T (carry _ _ F B (Base6.symm meet nest pullF h))) (Base6.n23 carry pullF pullB meet nest T F (tri
  T B B) B T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (nest T B B B T))
  (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.n23 carry pullF pullB meet nest T B B B T))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.exch_of carry
  pullF pullB meet nest eTBF T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B F T))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T F B (tri B B F) T)))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (carry _ _ T T (Base6.exch_of carry pullF pullB meet nest eFBT F)) (carry _ _ T T (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B B T F)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest
  T B (tri B B T) F T)) (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.exch_of carry pullF pullB meet nest
  eTBF T))))))))))) (Base6.n23 carry pullF pullB meet nest B B B (tri B F T) T)))))) (Base6.symm meet nest pullF (nest
  B B F T T))))))))))) (pullB B F B F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (pullB T T (tri B B F)
  (tri B T T) (Base6.trans meet nest pullF (pullF B B (tri (tri B B F) T T) (tri B (tri T T T) T) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B (tri B B F) T T)) (Base6.trans
  meet nest pullF (carry _ _ B T (pullB F T (tri B (tri B B F) T) (tri B B (tri T T T)) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ F T (Base6.n23 carry pullF pullB meet nest B B B F T)) (Base6.trans meet nest pullF (Base6.c1_of
  carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) T))) (nest T B (tri B B T) F T))) (Base6.trans meet
  nest pullF (carry _ _ T T (Base6.n23 carry pullF pullB meet nest B B B T F)) (Base6.trans meet nest pullF (carry _ _
  T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm
  meet nest pullF eFBT)) F))) (Base6.n23 carry pullF pullB meet nest T F B (tri B B F) T)))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.n23 carry pullF pullB
  meet nest B B B F T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet
  nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF))
  T))) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest T B B B T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
  nest _ _ T F (Base6.symm meet nest pullF (nest T B B B T))) (Base6.c3_of carry pullF pullB meet nest _ _ T F
  (Base6.c1_of carry pullF pullB meet nest _ _ B T h))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T F (tri F F B) B T)) (carry _ _ T T (Base6.n23 carry pullF pullB meet nest F
  F F B B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T T
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eTFB)) B))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F (tri F F B) T)
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest F F F B T)))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest
  pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) T)))
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  T F F F T)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest
  pullF (nest T F F F T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T F F) F T)))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T T (tri T F F) F T))
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF)) F))) (nest
  B T (tri T T F) F T))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ B T (Base6.n23 carry
  pullF pullB meet nest T T T F F)) (carry _ _ B T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF)) F)))) (Base6.trans meet nest pullF (carry _ _ B
  T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T T T F))) (Base6.symm meet nest pullF (nest
  B B (tri T T T) F T))))))))) (Base6.n23 carry pullF pullB meet nest B B B (tri T T T) T)))) (Base6.symm meet nest
  pullF (nest B T T T T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB T T (tri B F B) (tri B T
  T) (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF B B (tri (tri B F B) T T) (tri (tri B T T) T T)
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest B B (tri B T T) T T)) (Base6.trans meet nest pullF (carry _ _ B T (Base6.symm meet nest pullF (pullF F F
  (tri B (tri B F B) T) (tri B (tri B T T) T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F F B (tri B T T) T)) (Base6.symm meet nest pullF (nest F F B (tri B T T) T)))
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ (tri B T T) T (Base6.symm meet nest pullF
  h)) (nest T B B (tri B T T) T))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T T
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eFBT)) T))) (Base6.n23 carry pullF pullB meet nest T F B (tri B B T) T)) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.n23 carry pullF pullB meet nest B B B T T)) (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF (Base6.exch_of carry
  pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT)) T))) (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest T F F B (tri B B T))))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (carry _ _ T (tri B B T) (Base6.symm meet nest pullF h)) (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri T B B) B B T))) (Base6.trans meet nest pullF (carry _
  _ T T (nest T B B B B)) (carry _ _ T T (Base6.n23 carry pullF pullB meet nest T B B B B)))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (carry _ _ T T (Base6.exch_of carry pullF pullB meet nest eTBF B)) (Base6.symm
  meet nest pullF (nest T B B (tri B F B) T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _
  _ (tri B F B) T h) (Base6.trans meet nest pullF (nest F F B (tri B F B) T) (Base6.n23 carry pullF pullB meet nest F
  F B (tri B F B) T)))))))))) (Base6.n23 carry pullF pullB meet nest B B (tri B F B) T T))))))))) (pullB B B (tri B F
  B) (tri F F F) (Base6.trans meet nest pullF (pullF T T (tri (tri B F B) B B) (tri F (tri F F B) B) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri B F B) B B)) (Base6.trans
  meet nest pullF (carry _ _ T B (pullB B T (tri T (tri B F B) B) (tri T F (tri F F B)) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ B T (Base6.n23 carry pullF pullB meet nest T B F B B)) (nest T B (tri F B B) B T)) (Base6.trans
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T B (tri F B B) B T) (Base6.c3_of carry pullF pullB meet nest
  _ _ T B (nest F B B B T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
  meet nest _ _ T B (Base6.n23 carry pullF pullB meet nest F B B B T)) (Base6.c3_of carry pullF pullB meet nest _ _ T
  B (Base6.exch_of carry pullF pullB meet nest eFBT T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T B B B (tri B T T))) (Base6.symm meet nest pullF (nest T B B B (tri B T
  T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry
  pullF pullB meet nest _ _ B (tri B T T) h) (nest F F B B (tri B T T))) (Base6.trans meet nest pullF (Base6.n23 carry
  pullF pullB meet nest F F B B (tri B T T)) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest
  pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT))
  T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B B T))) (Base6.c3_of carry pullF pullB meet
  nest _ _ F F (Base6.symm meet nest pullF (nest F B B B T)))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest F F (tri F B B) B T)) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest F F (tri F B B) B T)) (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB))
  B)))))))))) (Base6.n23 carry pullF pullB meet nest T T F (tri F F B) B)))) (Base6.symm meet nest pullF (nest F F F B
  B)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB T B (tri F B T) (tri F F F) (Base6.symm meet
  nest pullF (Base6.symm meet nest pullF (pullF F F (tri (tri F B T) T B) (tri (tri F F F) T B) (Base6.symm meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (nest F F F T B)) (Base6.c3_of carry pullF pullB meet nest _
  _ F F (Base6.n23 carry pullF pullB meet nest F F F T B))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eBFT)) B))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F
  B F (tri F F B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F
  B F (tri F F B))) (Base6.c1_of carry pullF pullB meet nest _ _ F (tri F F B) (Base6.symm meet nest pullF h)))
  (Base6.trans meet nest pullF (nest T B B F (tri F F B)) (Base6.n23 carry pullF pullB meet nest T B B F (tri F F
  B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ T B (Base6.exch_of carry pullF pullB meet nest eBFT B)) (Base6.c3_of carry pullF pullB
  meet nest _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T B)))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B F (tri F F T) B)) (carry _ _ T B
  (Base6.exch_of carry pullF pullB meet nest eBFT T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (carry _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T T))) (Base6.symm meet nest
  pullF (nest T F (tri F F T) T B))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T B
  (Base6.exch_of carry pullF pullB meet nest eTFB T)) (Base6.trans meet nest pullF (nest F F (tri F B T) T B)
  (Base6.n23 carry pullF pullB meet nest F F (tri F B T) T B)))))))))))) (Base6.trans meet nest pullF (pullF B B (tri
  F B T) (tri T T T) (Base6.trans meet nest pullF (pullF F F (tri B B (tri F B T)) (tri B (tri B T T) T) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B B (tri F B T))) (Base6.symm meet nest pullF (nest F F B
  B (tri F B T)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B (tri F B T) (Base6.symm
  meet nest pullF h)) (Base6.trans meet nest pullF (nest T B B B (tri F B T)) (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest T (tri B B B) F B T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (carry _ _ T T (nest B B B F B)) (Base6.trans meet nest pullF (carry _ _ T T (Base6.n23 carry pullF pullB meet nest
  B B B F B)) (carry _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet
  nest pullF (Base6.symm meet nest pullF eTBF)) B))))) (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest T B B B B))) (Base6.trans meet nest pullF (carry _ _ T T
  (Base6.symm meet nest pullF (nest T B B B B))) (carry _ _ T T (Base6.c1_of carry pullF pullB meet nest _ _ B B
  h)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T T (nest
  F F B B B)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F (tri F B B) B T) (Base6.c3_of
  carry pullF pullB meet nest _ _ T F (nest F B B B T)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
  meet nest _ _ T F (Base6.n23 carry pullF pullB meet nest F B B B T)) (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ T F (Base6.exch_of carry pullF pullB meet nest eFBT T)) (Base6.c3_of carry pullF pullB
  meet nest _ _ T F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B T T)))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F
  B (tri B B T) T)) (Base6.trans meet nest pullF (carry _ _ T T (Base6.exch_of carry pullF pullB meet nest eFBT T))
  (Base6.symm meet nest pullF (nest T B B (tri B T T) T)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ (tri B T T) T h) (Base6.trans meet nest pullF (nest F F B (tri B T T) T) (Base6.n23 carry pullF
  pullB meet nest F F B (tri B T T) T))))))) (Base6.n23 carry pullF pullB meet nest B B T T T))) (Base6.symm meet nest
  pullF (pullB B B (tri F B F) (tri T T T) (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF F F (tri
  (tri F B F) B B) (tri (tri T T T) B B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri T T T) B B)) (carry _ _ F B
  (Base6.symm meet nest pullF (pullF T T (tri (tri F F B) F B) (tri F (tri T T T) B) (Base6.symm meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest F T T T B)) (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.exch_of carry pullF pullB meet nest eFTB B))
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T h)))) (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest T T F F B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest T T T (tri T F F) B)) (carry _ _ T B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF)) F)))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T B T (tri T T F) B) (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.n23 carry pullF pullB meet nest T T T F B))
  (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF)) B))))) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T B B T (tri T T B))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest T B B T (tri T T B))) (Base6.c1_of carry pullF pullB meet nest _ _ T (tri T T B)
  h))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F F B T (tri T T
  B)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B T (tri T T B)) (Base6.c3_of carry
  pullF pullB meet nest _ _ F F (Base6.exch_of carry pullF pullB meet nest eBTF B)))) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  T T T F B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T
  (tri T T F) B)) (carry _ _ F B (Base6.exch_of carry pullF pullB meet nest eFTB F))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ F B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T
  B F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F T (tri T T B) F B)) (Base6.c1_of carry pullF
  pullB meet nest _ _ F B (Base6.exch_of carry pullF pullB meet nest eFTB B)))) (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ F B (Base6.c3_of carry pullF pullB meet nest _ _ T T h)) (Base6.trans
  meet nest pullF (nest T T (tri F F B) F B) (Base6.n23 carry pullF pullB meet nest T T (tri F F B) F B)))))))))))
  (Base6.trans meet nest pullF (carry _ _ F B (nest F F B F B)) (Base6.n23 carry pullF pullB meet nest F F (tri F B F)
  B B))))))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF meet nest in
/-- `TTF ~ BFF` ties `T` and `F`: `col3_TBB_FFB` at the letters renamed, and the exchange at `T` ties `F` -/
theorem col3_TTF_BFF (h : K (tri T T F) (tri B F F)) : K T F :=
  (Base6.symm meet nest pullF (collapse_third_back (F := F) (B := B) (T := T) carry pullF pullB eBTF meet nest
    (col3_TBB_FFB (F := T) (B := F) (T := B) carry pullF pullB (RG.Any3.of_BFT_BTF_FTB_FBT carry pullF pullB meet nest
    eBFT eBTF eFTB) eTBF eBTF eFTB eBFT eTFB meet nest (Base6.symm meet nest pullF h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TTB ~ FBB` ties `T` and `F`: `col3_TBB_FFB` at the letters renamed -/
theorem col3_TTB_FBB (h : K (tri T T B) (tri F B B)) : K T F :=
  (Base6.symm meet nest pullF (col3_TBB_FFB (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
    meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF meet nest in
/-- `TFF ~ BBF` ties `T` and `F`: `col3_TBB_FFB` at the letters renamed, and the exchange at `T` ties `F` -/
theorem col3_TFF_BBF (h : K (tri T F F) (tri B B F)) : K T F :=
  (Base6.symm meet nest pullF (collapse_third_back (F := F) (B := B) (T := T) carry pullF pullB eBTF meet nest
    (Base6.symm meet nest pullF (col3_TBB_FFB (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF
    (RG.Any3.of_BFT_BTF_FTB_FBT carry pullF pullB meet nest eBFT eBTF eFTB) eTFB eBFT meet nest h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FTT ~ BBT` ties `T` and `F`: `col3_TBB_FFB` at the letters renamed -/
theorem col3_FTT_BBT (h : K (tri F T T) (tri B B T)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TBB_FFB (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFT ~ BTT` ties `T` and `F`: `col3_TBB_FFB` at the letters renamed -/
theorem col3_FFT_BTT (h : K (tri F F T) (tri B T T)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (col3_TBB_FFB (F := F) (B :=
    T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB meet nest in
/-- `TFT ~ TFF` ties `T` and `F` -/
theorem col3_TFT_TFF (h : K (tri T F T) (tri T F F)) : K T F :=
  have q1 : K (tri T F (tri T F F)) (tri T F (tri F F F)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest T F T F F)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
    meet nest _ _ F F h) (Base6.glue_of carry pullF pullB meet nest T F F F F)))
  have q2 : K F T := (pullB F F F T (pullF T F (tri F F F) (tri T F F) (Base6.symm meet nest pullF q1)))
  (Base6.symm meet nest pullF q2)

include carry pullF pullB eBTF meet nest in
/-- `TBT ~ TBB` ties `T` and `F`: `T` and `B` by the cancellation, and the exchange at `T` ties `F` -/
theorem col3_TBT_TBB (h : K (tri T B T) (tri T B B)) : K T F :=
  (Base6.symm meet nest pullF (collapse_third_back (F := F) (B := B) (T := T) carry pullF pullB eBTF meet nest
    (Base6.symm meet nest pullF (pullF T B T B h))))

include carry pullF pullB meet nest in
/-- `FTT ~ FTF` ties `T` and `F`: `col3_TFT_TFF` at the letters renamed -/
theorem col3_FTT_FTF (h : K (tri F T T) (tri F T F)) : K T F :=
  (Base6.symm meet nest pullF (col3_TFT_TFF (F := T) (T := F) carry pullF pullB meet nest (Base6.symm meet nest pullF
    h)))

include carry pullF pullB eBFT meet nest in
/-- `FBF ~ FBB` ties `T` and `F`: `F` and `B` by the cancellation, and the exchange at `F` ties `T` -/
theorem col3_FBF_FBB (h : K (tri F B F) (tri F B B)) : K T F :=
  (collapse_third_back (F := T) (B := B) (T := F) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF (pullF
    F B F B h)))

include carry pullF pullB eFTB meet nest in
/-- `BTT ~ BTB` ties `T` and `F`: `col3_TFT_TFF` at the letters renamed -/
theorem col3_BTT_BTB (h : K (tri B T T) (tri B T B)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_TFT_TFF (F := T) (T := B) carry pullF pullB meet nest (Base6.symm meet nest pullF h))))

include carry pullF pullB eTBF meet nest in
/-- `BFF ~ BFB` ties `T` and `F`: `F` and `B` by the cancellation, and the exchange at `B` ties `T` -/
theorem col3_BFF_BFB (h : K (tri B F F) (tri B F B)) : K T F :=
  (meet T F B (MetaClose.collapse_third (F := F) (B := T) (T := B) carry pullF pullB meet nest eTBF (pullF B F F B h))
    (pullF B F F B h))

include carry pullF pullB meet nest in
/-- `BTB ~ BFB` ties `T` and `F` -/
theorem col3_BTB_BFB (h : K (tri B T B) (tri B F B)) : K T F :=
  have q1 : K (tri B T (tri B T B)) (tri B F (tri B T B)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest B T B T B)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
    meet nest _ _ T B h) (Base6.glue_of carry pullF pullB meet nest B F B T B)))
  have q2 : K F T := (pullB B B F T (pullF B B (tri F B B) (tri T B B) (Base6.trans meet nest pullF (Base6.symm meet
    nest pullF (Base6.n23 carry pullF pullB meet nest B B F B B)) (Base6.trans meet nest pullF (carry _ _ B B (pullB T
    B (tri B F B) (tri B T B) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B F B T B)
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF q1) (Base6.symm meet nest pullF (Base6.glue_of carry
    pullF pullB meet nest B T B T B)))))) (Base6.n23 carry pullF pullB meet nest B B T B B)))))
  (Base6.symm meet nest pullF q2)

include carry pullF pullB eTFB meet nest in
/-- `TFT ~ TBT` ties `T` and `F`: `col3_BTB_BFB` at the letters renamed -/
theorem col3_TFT_TBT (h : K (tri T F T) (tri T B T)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_BTB_BFB (F := B) (B := T) (T := F) carry pullF pullB meet nest h)))

include carry pullF pullB eFTB meet nest in
/-- `FTF ~ FBF` ties `T` and `F`: `col3_BTB_BFB` at the letters renamed -/
theorem col3_FTF_FBF (h : K (tri F T F) (tri F B F)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_BTB_BFB (F := B) (B := F) (T := T) carry pullF pullB meet nest h))))

include carry pullF pullB eTBF meet nest in
/-- `FBB ~ BFB` ties `T` and `F` -/
theorem col3_FBB_BFB (h : K (tri F B B) (tri B F B)) : K T F :=
  have q1 : K (tri F B (tri B B B)) (tri B F (tri B B B)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest F B B B B)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
    meet nest _ _ B B h) (Base6.glue_of carry pullF pullB meet nest B F B B B)))
  have q2 : K (tri B F (tri B B B)) (tri B B (tri F B B)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest B F B B B)) (Base6.trans meet nest pullF (carry _ _ B B h) (Base6.n23 carry
    pullF pullB meet nest B B F B B)))
  have q3 : K (tri B B (tri F B B)) (tri B B (tri B F B)) := (Base6.c3_of carry pullF pullB meet nest _ _ B B h)
  have q4 : K (tri T B (tri B B B)) (tri B B (tri B F B)) := (Base6.exch_of carry pullF pullB meet nest eTBF B)
  have q5 : K F T := (pullB B B F T (pullB B B (tri F B B) (tri T B B) (Base6.trans meet nest pullF (Base6.glue_of
    carry pullF pullB meet nest F B B B B) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF (Base6.trans meet nest pullF q1 q2) q3) (Base6.symm meet nest pullF q4)) (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest T B B B B))))))
  (Base6.symm meet nest pullF q5)

include carry pullF pullB eFTB eBFT meet nest in
/-- `TFT ~ FTT` ties `T` and `F`: `F` passes the cube of `T`, and the exchange at `T` carries `B` to `F`, so `B` and
`F` are tied, and the exchange at `F` ties `T` -/
theorem col3_TFT_FTT (h : K (tri T F T) (tri F T T)) : K T F :=
  have q1 : K B F :=
    (MetaClose.mp carry pullF pullB meet nest T T B F (pullF T T _ _ (Base6.trans meet nest pullF (Base6.symm meet
      nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB T)) (Base6.symm meet nest pullF (cube_pass carry
      pullF pullB meet nest h)))))
  (collapse_third_back (F := T) (B := B) (T := F) carry pullF pullB eBFT meet nest q1)

include carry pullF pullB eBTF eTFB meet nest in
/-- `TFF ~ FTF` ties `T` and `F`: `col3_TFT_FTT` at the letters renamed -/
theorem col3_TFF_FTF (h : K (tri T F F) (tri F T F)) : K T F :=
  (Base6.symm meet nest pullF (col3_TFT_FTT (F := T) (B := B) (T := F) carry pullF pullB eTFB eBTF meet nest
    (Base6.symm meet nest pullF h)))

include carry pullF pullB eFBT meet nest in
/-- `TBT ~ BTT` ties `T` and `F`: `T` and `B` pass each other, so `T` passes the cube of `B`, and the exchange at `B`
carries `T` to `F` -/
theorem col3_TBT_BTT (h : K (tri T B T) (tri B T T)) : K T F :=
  have q1 : K (tri B T B) (tri T B B) :=
    (Spine.Six.tail2 carry pullF pullB meet nest (Base6.symm meet nest pullF h) B)
  (pullB B (tri B B B) T F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (cube_pass carry pullF pullB meet
    nest q1)) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT B))))

include carry pullF pullB eFBT meet nest in
/-- `TBB ~ BTB` ties `T` and `F`: `col3_FBB_BFB` at the letters renamed -/
theorem col3_TBB_BTB (h : K (tri T B B) (tri B T B)) : K T F :=
  (Base6.symm meet nest pullF (col3_FBB_BFB (F := T) (B := B) (T := F) carry pullF pullB eFBT meet nest h))

include carry pullF pullB eTBF meet nest in
/-- `FBF ~ BFF` ties `T` and `F`: `col3_TBT_BTT` at the letters renamed -/
theorem col3_FBF_BFF (h : K (tri F B F) (tri B F F)) : K T F :=
  (Base6.symm meet nest pullF (col3_TBT_BTT (F := T) (B := B) (T := F) carry pullF pullB eTBF meet nest h))

include carry pullF pullB meet nest in
/-- `TBT ~ FBT` ties `T` and `F` -/
theorem col3_TBT_FBT (h : K (tri T B T) (tri F B T)) : K T F :=
  have q1 : K (tri T B (tri T B T)) (tri F B (tri T B T)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest T B T B T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
    meet nest _ _ B T h) (Base6.glue_of carry pullF pullB meet nest F B T B T)))
  have q2 : K F T := (pullB B T F T (pullB B T (tri F B T) (tri T B T) (Base6.trans meet nest pullF (Base6.glue_of
    carry pullF pullB meet nest F B T B T) (Base6.trans meet nest pullF (Base6.symm meet nest pullF q1) (Base6.symm
    meet nest pullF (Base6.glue_of carry pullF pullB meet nest T B T B T))))))
  (Base6.symm meet nest pullF q2)

include carry pullF pullB eFTB meet nest in
/-- `TFT ~ BFT` ties `T` and `F`: `col3_TBT_FBT` at the letters renamed -/
theorem col3_TFT_BFT (h : K (tri T F T) (tri B F T)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_TBT_FBT (F := B) (B := F) (T := T) carry pullF pullB meet nest h))))

include carry pullF pullB eFTB meet nest in
/-- `TFB ~ BFB` ties `T` and `F`: `col3_TBT_FBT` at the letters renamed -/
theorem col3_TFB_BFB (h : K (tri T F B) (tri B F B)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_TBT_FBT (F := T) (B := F) (T := B) carry pullF pullB meet nest (Base6.symm meet nest pullF h))))

include carry pullF pullB meet nest in
/-- `TBF ~ FBF` ties `T` and `F`: `col3_TBT_FBT` at the letters renamed -/
theorem col3_TBF_FBF (h : K (tri T B F) (tri F B F)) : K T F :=
  (Base6.symm meet nest pullF (col3_TBT_FBT (F := T) (B := B) (T := F) carry pullF pullB meet nest (Base6.symm meet
    nest pullF h)))

include carry pullF pullB eTFB meet nest in
/-- `FTF ~ BTF` ties `T` and `F`: `col3_TBT_FBT` at the letters renamed -/
theorem col3_FTF_BTF (h : K (tri F T F) (tri B T F)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TBT_FBT (F := B) (B := T) (T := F) carry pullF pullB meet nest h)))

include carry pullF pullB eTFB meet nest in
/-- `FTB ~ BTB` ties `T` and `F`: `col3_TBT_FBT` at the letters renamed -/
theorem col3_FTB_BTB (h : K (tri F T B) (tri B T B)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (col3_TBT_FBT (F := F) (B :=
    T) (T := B) carry pullF pullB meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eTBF eFBT meet nest in
/-- `BTT ~ BFT` ties `T` and `F` -/
theorem col3_BTT_BFT (h : K (tri B T T) (tri B F T)) : K T F :=
  have q1 : K (tri F B (tri B B T)) (tri B B (tri B T T)) := (Base6.exch_of carry pullF pullB meet nest eFBT T)
  have q2 : K (tri B B (tri B T T)) (tri B B (tri B F T)) := (Base6.c3_of carry pullF pullB meet nest _ _ B B h)
  have q3 : K (tri T B (tri B B T)) (tri B B (tri B F T)) := (Base6.exch_of carry pullF pullB meet nest eTBF T)
  have q4 : K F T := (pullB B B F T (pullB B T (tri F B B) (tri T B B) (Base6.trans meet nest pullF (Base6.glue_of
    carry pullF pullB meet nest F B B B T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF q1 q2) (Base6.symm meet nest pullF q3)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB
    meet nest T B B B T))))))
  (Base6.symm meet nest pullF q4)

include carry pullF pullB eBFT meet nest in
/-- `TFF ~ TBF` ties `T` and `F`: `F` and `B` by the cancellation, and the exchange at `F` ties `T` -/
theorem col3_TFF_TBF (h : K (tri T F F) (tri T B F)) : K T F :=
  (collapse_third_back (F := T) (B := B) (T := F) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    (MetaClose.mp carry pullF pullB meet nest T F F B h)))

include carry pullF pullB eBFT meet nest in
/-- `TFB ~ TBB` ties `T` and `F`: `F` and `B` by the cancellation, and the exchange at `F` ties `T` -/
theorem col3_TFB_TBB (h : K (tri T F B) (tri T B B)) : K T F :=
  (collapse_third_back (F := T) (B := B) (T := F) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    (MetaClose.mp carry pullF pullB meet nest T B F B h)))

include carry pullF pullB eBTF meet nest in
/-- `FTT ~ FBT` ties `T` and `F`: `T` and `B` by the cancellation, and the exchange at `T` ties `F` -/
theorem col3_FTT_FBT (h : K (tri F T T) (tri F B T)) : K T F :=
  (Base6.symm meet nest pullF (collapse_third_back (F := F) (B := B) (T := T) carry pullF pullB eBTF meet nest
    (Base6.symm meet nest pullF (MetaClose.mp carry pullF pullB meet nest F T T B h))))

include carry pullF pullB eBTF meet nest in
/-- `FTB ~ FBB` ties `T` and `F`: `T` and `B` by the cancellation, and the exchange at `T` ties `F` -/
theorem col3_FTB_FBB (h : K (tri F T B) (tri F B B)) : K T F :=
  (Base6.symm meet nest pullF (collapse_third_back (F := F) (B := B) (T := T) carry pullF pullB eBTF meet nest
    (Base6.symm meet nest pullF (MetaClose.mp carry pullF pullB meet nest F B T B h))))

include carry pullF pullB eTBF eFBT meet nest in
/-- `BTF ~ BFF` ties `T` and `F`: `col3_BTT_BFT` at the letters renamed -/
theorem col3_BTF_BFF (h : K (tri B T F) (tri B F F)) : K T F :=
  (Base6.symm meet nest pullF (col3_BTT_BFT (F := T) (B := B) (T := F) carry pullF pullB eFBT eTBF meet nest
    (Base6.symm meet nest pullF h)))

include carry pullF pullB meet nest in
/-- `TBB ~ FBB` ties `T` and `F` -/
theorem col3_TBB_FBB (h : K (tri T B B) (tri F B B)) : K T F :=
  have q1 : K (tri T B (tri B B T)) (tri F B (tri B B T)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest T B B B T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
    meet nest _ _ B T h) (Base6.glue_of carry pullF pullB meet nest F B B B T)))
  have q2 : K F T := (pullB B B F T (pullB B T (tri F B B) (tri T B B) (Base6.trans meet nest pullF (Base6.glue_of
    carry pullF pullB meet nest F B B B T) (Base6.trans meet nest pullF (Base6.symm meet nest pullF q1) (Base6.symm
    meet nest pullF (Base6.glue_of carry pullF pullB meet nest T B B B T))))))
  (Base6.symm meet nest pullF q2)

include carry pullF pullB eFTB meet nest in
/-- `TFF ~ BFF` ties `T` and `F`: `col3_TBB_FBB` at the letters renamed -/
theorem col3_TFF_BFF (h : K (tri T F F) (tri B F F)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_TBB_FBB (F := B) (B := F) (T := T) carry pullF pullB meet nest h))))

include carry pullF pullB eTFB meet nest in
/-- `FTT ~ BTT` ties `T` and `F`: `col3_TBB_FBB` at the letters renamed -/
theorem col3_FTT_BTT (h : K (tri F T T) (tri B T T)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TBB_FBB (F := B) (B := T) (T := F) carry pullF pullB meet nest h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TBF ~ BBT` ties `T` and `F` -/
theorem col3_TBF_BBT (h : K (tri T B F) (tri B B T)) : K T F :=
  (Base6.symm meet nest pullF (pullB T B F T (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF B F (tri F
  T B) (tri T T B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.symm meet nest pullF (pullB T T (tri B T F)
  (tri T T B) (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF F F (tri (tri B T F) T T) (tri (tri T T
  B) T T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest F F (tri T T B) T T)) (carry _ _ F T (Base6.symm meet nest pullF (pullF
  F F (tri (tri F B T) F T) (tri F (tri T T B) T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ F F (Base6.symm meet nest pullF (nest F T T B T))) (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest F F (tri F T T) B T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F (tri
  F T T) B T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest
  pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) T)))
  (nest B F (tri F F T) B T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ B T (Base6.n23
  carry pullF pullB meet nest F F F T B)) (Base6.trans meet nest pullF (carry _ _ B T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) B)))
  (Base6.n23 carry pullF pullB meet nest B B F (tri F F B) T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ B B (Base6.n23 carry pullF pullB meet nest F F F B T)) (Base6.trans meet nest pullF (Base6.c3_of
  carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) T))) (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest B B T F (tri F F T))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B B T F (tri F F T))) (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ F (tri F F T) (Base6.symm meet nest pullF h)) (nest T B F F (tri F F
  T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri B F F)
  F F T)) (Base6.trans meet nest pullF (carry _ _ T T (nest B F F F F)) (carry _ _ T T (Base6.n23 carry pullF pullB
  meet nest B F F F F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T T (Base6.exch_of
  carry pullF pullB meet nest eBFT F)) (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F F F T F))) (Base6.symm meet nest pullF (nest T F (tri F F T) F T))))
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.exch_of carry pullF pullB meet
  nest eTFB T)) (Base6.trans meet nest pullF (nest F F (tri F B T) F T) (Base6.n23 carry pullF pullB meet nest F F
  (tri F B T) F T))))))))))) (Base6.trans meet nest pullF (carry _ _ F T (nest F B T F T)) (Base6.n23 carry pullF
  pullB meet nest F F (tri B T F) T T)))))))))) (pullF B B (tri B F (tri B T F)) (tri T B (tri B B F)) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _
  _ B B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F B T F))) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (nest B F B T F))) (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest B B (tri B F B) T F)))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (nest B B (tri B F B) T F)) (Base6.c1_of carry pullF pullB meet nest _ _
  T F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm
  meet nest pullF eTBF)) B)))) (Base6.trans meet nest pullF (nest T B (tri B B B) T F) (Base6.n23 carry pullF pullB
  meet nest T B (tri B B B) T F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (nest B B B T F)) (Base6.c3_of carry pullF pullB meet nest _
  _ T B (Base6.n23 carry pullF pullB meet nest B B B T F))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eFBT)) F))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B
  F B (tri B B F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T B
  F B (tri B B F))) (Base6.c1_of carry pullF pullB meet nest _ _ B (tri B B F) h)) (Base6.trans meet nest pullF (nest
  B B T B (tri B B F)) (Base6.n23 carry pullF pullB meet nest B B T B (tri B B F)))))))) (Base6.trans meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eTBF F) (Base6.trans meet nest pullF (pullB T T (tri B B (tri B F F))
  (tri T T (tri B B B)) (Base6.trans meet nest pullF (pullF F F (tri (tri B B (tri B F F)) T T) (tri T (tri T B (tri B
  B T)) T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F
  (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) F)))) (Base6.c3_of carry pullF pullB meet nest _
  _ F F (nest T B (tri B B F) T T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F
  (carry _ _ T T (Base6.n23 carry pullF pullB meet nest B B B F T))) (Base6.c3_of carry pullF pullB meet nest _ _ F F
  (carry _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF
  (Base6.symm meet nest pullF eTBF)) T))))))) (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T B B B T))) (Base6.symm meet nest pullF (nest T T (tri B B B) T T)))))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T B B B))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T T B B B)) (Base6.c1_of carry pullF pullB meet nest
  _ _ B B (Base6.symm meet nest pullF (pullB T T (tri B T F) (tri T T B) (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF (pullF F F (tri (tri B T F) T T) (tri (tri T T B) T T) (Base6.symm meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri T T
  B) T T)) (carry _ _ F T (Base6.symm meet nest pullF (pullF F F (tri (tri F B T) F T) (tri F (tri T T B) T)
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (nest F T
  T B T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F T T) B T))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (nest F F (tri F T T) B T)) (Base6.trans meet nest pullF (Base6.c1_of carry
  pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm
  meet nest pullF (Base6.symm meet nest pullF eBFT)) T))) (nest B F (tri F F T) B T)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ B T (Base6.n23 carry pullF pullB meet nest F F F T B)) (Base6.trans meet
  nest pullF (carry _ _ B T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet
  nest pullF (Base6.symm meet nest pullF eBFT)) B))) (Base6.n23 carry pullF pullB meet nest B B F (tri F F B) T)))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.n23 carry pullF pullB meet nest
  F F F B T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest
  pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) T)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B T F (tri F F T))))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B B T F (tri F F
  T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F (tri F F T) (Base6.symm meet nest
  pullF h)) (nest T B F F (tri F F T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest T (tri B F F) F F T)) (Base6.trans meet nest pullF (carry _ _ T T (nest B F F F F)) (carry _ _
  T T (Base6.n23 carry pullF pullB meet nest B F F F F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (carry _ _ T T (Base6.exch_of carry pullF pullB meet nest eBFT F)) (Base6.trans meet nest pullF (carry _ _ T T
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T F))) (Base6.symm meet nest pullF (nest T
  F (tri F F T) F T)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.exch_of
  carry pullF pullB meet nest eTFB T)) (Base6.trans meet nest pullF (nest F F (tri F B T) F T) (Base6.n23 carry pullF
  pullB meet nest F F (tri F B T) F T))))))))))) (Base6.trans meet nest pullF (carry _ _ F T (nest F B T F T))
  (Base6.n23 carry pullF pullB meet nest F F (tri B T F) T T))))))))))) (Base6.trans meet nest pullF (nest B T F B B)
  (Base6.trans meet nest pullF (carry _ _ B B (Base6.symm meet nest pullF (pullB T T (tri F F T) (tri T F B)
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF T T (tri (tri F F T) T T) (tri (tri T F B) T T)
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T (tri T F B) T T)) (carry _ _ T T (Base6.symm meet nest pullF (pullF T T
  (tri (tri T F F) T T) (tri T (tri T F B) T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest T T T (tri T F B) T)) (carry _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry
  pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF)) B)))) (Base6.trans meet nest
  pullF (Base6.n23 carry pullF pullB meet nest T B T (tri T T B) T) (Base6.c3_of carry pullF pullB meet nest _ _ T B
  (Base6.n23 carry pullF pullB meet nest T T T B T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFTB)) T))) (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest T B F T (tri T T T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T
  B F T (tri T T T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T (tri T T T) h) (nest
  B B T T (tri T T T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri B T T) T T T)) (carry _ _ B T (nest B T T
  T T))) (Base6.trans meet nest pullF (carry _ _ B T (Base6.n23 carry pullF pullB meet nest B T T T T)) (carry _ _ B T
  (Base6.exch_of carry pullF pullB meet nest eBTF T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (carry _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F T))) (Base6.symm meet nest
  pullF (nest B T (tri T T F) T T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T
  (Base6.exch_of carry pullF pullB meet nest eBTF F)) (Base6.trans meet nest pullF (nest T T (tri T F F) T T)
  (Base6.n23 carry pullF pullB meet nest T T (tri T F F) T T))))))))))) (Base6.trans meet nest pullF (carry _ _ T T
  (nest T F F T T)) (Base6.n23 carry pullF pullB meet nest T T (tri F F T) T T)))))))))) (Base6.n23 carry pullF pullB
  meet nest B F F T B)))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TTF ~ FTB` ties `T` and `F`: `col3_TBF_BBT` at the letters renamed -/
theorem col3_TTF_FTB (h : K (tri T T F) (tri F T B)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TBF_BBT (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest (Base6.symm
    meet nest pullF h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TTB ~ BTF` ties `T` and `F`: `col3_TBF_BBT` at the letters renamed -/
theorem col3_TTB_BTF (h : K (tri T T B) (tri B T F)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (col3_TBF_BBT (F := F) (B :=
    T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TFB ~ FFT` ties `T` and `F`: `col3_TBF_BBT` at the letters renamed -/
theorem col3_TFB_FFT (h : K (tri T F B) (tri F F T)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_TBF_BBT (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB
    eBFT meet nest h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFB ~ BFT` ties `T` and `F`: `col3_TBF_BBT` at the letters renamed -/
theorem col3_FFB_BFT (h : K (tri F F B) (tri B F T)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_TBF_BBT (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest (Base6.symm
    meet nest pullF h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FBT ~ BBF` ties `T` and `F`: `col3_TBF_BBT` at the letters renamed -/
theorem col3_FBT_BBF (h : K (tri F B T) (tri B B F)) : K T F :=
  (Base6.symm meet nest pullF (col3_TBF_BBT (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TTF ~ FFT` ties `T` and `F` -/
theorem col3_TTF_FFT (h : K (tri T T F) (tri F F T)) : K T F :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB B F B T (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF (pullB F B (tri B B F) (tri T B F) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (nest T B F F B) (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest T B F F B) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (pullB F T
  (tri B B F) (tri F F B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB
  T F (tri B (tri B F F) T) (tri (tri F F B) F T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri F F B) F T T F)
  (Base6.n23 carry pullF pullB meet nest (tri F F B) F T T F)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ (tri F F B) F h) (Base6.trans meet nest pullF (nest F F B F (tri F F T)) (Base6.n23 carry pullF
  pullB meet nest F F B F (tri F F T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ F F (Base6.exch_of carry pullF pullB meet nest eBFT T)) (Base6.c3_of carry pullF pullB
  meet nest _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T T)))) (Base6.trans meet
  nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (carry _ _ F T (Base6.symm meet nest pullF h)))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (nest F T
  T F T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F T T) F T)))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F (tri
  F T T) F T)) (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) T)))) (Base6.trans meet nest pullF
  (nest B F (tri F F T) F T) (Base6.trans meet nest pullF (carry _ _ B T (Base6.n23 carry pullF pullB meet nest F F F
  T F)) (carry _ _ B T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eBFT)) F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _
  _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F F F))) (Base6.trans meet nest pullF
  (carry _ _ B T (Base6.symm meet nest pullF (nest B F F F F))) (Base6.n23 carry pullF pullB meet nest B (tri B F F) F
  F T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B (tri B F F) (Base6.symm meet nest
  pullF h)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri B F
  F) T T F)) (Base6.symm meet nest pullF (nest B (tri B F F) T T F)))))))))) (Base6.symm meet nest pullF (nest B B F F
  T))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF
  F) (pullF T T (tri B B (tri B F F)) (tri F (tri T T B) F) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) F)))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest T B B B F))) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest
  pullF (nest T B B B F))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest T T (tri T B B) B F)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T T (tri T B B) B F))
  (Base6.c1_of carry pullF pullB meet nest _ _ B F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFTB)) B)))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest F T (tri T T B) B F) (Base6.trans meet nest pullF (carry _ _ F F (Base6.n23 carry
  pullF pullB meet nest T T T B B)) (carry _ _ F F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFTB)) B))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (nest F F T (tri T T B) F)) (Base6.c1_of carry pullF pullB meet nest _ _
  (tri T T B) F (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF (nest T T F (tri T T B) F) (Base6.n23
  carry pullF pullB meet nest T T F (tri T T B) F))))))) (Base6.trans meet nest pullF (carry _ _ F F (Base6.symm meet
  nest pullF (pullB T T (tri B B T) (tri T T B) (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF T T
  (tri (tri B B T) T T) (tri (tri T T B) T T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T T B) T T)) (carry _ _
  T T (Base6.symm meet nest pullF (pullF T T (tri (tri T B B) T T) (tri T (tri T T B) T) (Base6.symm meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest T T T B T)) (Base6.trans meet nest pullF (Base6.c3_of
  carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFTB)) T))) (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest T T F T (tri T T T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (nest T T F T (tri T T T))) (Base6.c1_of carry pullF pullB meet nest _ _ T (tri T T T) h))
  (Base6.trans meet nest pullF (nest F F T T (tri T T T)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F (tri F T T) T T T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (carry _ _ F T (nest F T T T T)) (carry _ _ F T (Base6.n23 carry pullF pullB meet nest F T T T T)))
  (Base6.trans meet nest pullF (carry _ _ F T (Base6.exch_of carry pullF pullB meet nest eFTB T)) (carry _ _ F T
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T B T))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F T (tri T T B) T T)) (Base6.c1_of carry pullF pullB
  meet nest _ _ T T (Base6.exch_of carry pullF pullB meet nest eFTB B))) (Base6.trans meet nest pullF (nest T T (tri T
  B B) T T) (Base6.n23 carry pullF pullB meet nest T T (tri T B B) T T)))))))))) (Base6.trans meet nest pullF (carry _
  _ T T (nest T B B T T)) (Base6.n23 carry pullF pullB meet nest T T (tri B B T) T T)))))))))) (Base6.symm meet nest
  pullF (pullF F F (tri B T (tri T T F)) (tri F (tri B B T) F) (Base6.symm meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F
  (Base6.symm meet nest pullF (nest F B B T F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F F (tri F B B) T F)) (Base6.symm meet nest pullF (nest F F (tri F B B) T F))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T F
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eTFB)) B))) (nest T F (tri F F B) T F)) (Base6.trans meet nest pullF (carry _ _ T F (Base6.n23 carry
  pullF pullB meet nest F F F B T)) (carry _ _ T F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) T)))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ T F (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest
  pullF h))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T T F (tri T T F) F)) (Base6.c1_of carry
  pullF pullB meet nest _ _ (tri T T F) F h))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F F T
  (tri T T F) F) (Base6.n23 carry pullF pullB meet nest F F T (tri T T F) F)) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.n23 carry pullF pullB meet nest T T T F F)) (Base6.c3_of
  carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF)) F))))))))))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T h)
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T F F T))) (Base6.trans meet nest pullF (carry
  _ _ B T (Base6.symm meet nest pullF (pullB T T (tri F B B) (tri T F F) (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF (pullF F F (tri (tri F B B) T T) (tri (tri T F F) T T) (Base6.symm meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F
  (nest T F F T T)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T (tri F F T) T)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F T (tri F F T) T)) (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ (tri F F T) T (Base6.symm meet nest pullF h)) (nest T T F (tri F F T)
  T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T T (Base6.exch_of carry pullF pullB meet
  nest eTFB T)) (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F F F B T))) (Base6.symm meet nest pullF (nest T F (tri F F B) T T)))) (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.exch_of carry pullF pullB meet nest eTFB B)) (Base6.trans
  meet nest pullF (nest F F (tri F B B) T T) (Base6.n23 carry pullF pullB meet nest F F (tri F B B) T T))))))))))))
  (Base6.n23 carry pullF pullB meet nest B F B B T))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ B F (pullB T T (tri B B T) (tri T T B) (Base6.trans meet nest pullF
  (pullF T T (tri (tri B B T) T T) (tri T (tri T B T) T) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T (tri B B T) T T)) (Base6.trans meet nest pullF (carry _ _ T T (pullF T T
  (tri T (tri B B T) T) (tri T T (tri T B T)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (nest T B B T T)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T B B) T
  T)) (Base6.symm meet nest pullF (nest T T (tri T B B) T T)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eFTB)) B))) (Base6.trans meet nest pullF (nest F T (tri T T B) T T) (carry _ _ F T
  (Base6.n23 carry pullF pullB meet nest T T T B T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (carry _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF
  (Base6.symm meet nest pullF eFTB)) T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F T (tri T
  T T) T)) (Base6.c1_of carry pullF pullB meet nest _ _ (tri T T T) T (Base6.symm meet nest pullF h)))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (nest T T F (tri T T T) T) (Base6.n23 carry pullF pullB meet nest T T F
  (tri T T T) T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF
  pullB meet nest F T T T T)) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.exch_of carry pullF pullB meet
  nest eFTB T)))))))) (Base6.n23 carry pullF pullB meet nest T T T (tri T B T) T)))) (Base6.symm meet nest pullF (nest
  T T B T T))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F T T B))) (Base6.trans meet
  nest pullF (carry _ _ B B (Base6.symm meet nest pullF (pullB T T (tri B F F) (tri F T T) (Base6.symm meet nest pullF
  (Base6.symm meet nest pullF (pullF F F (tri (tri B F F) T T) (tri (tri F T T) T T) (Base6.symm meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F T T) T
  T)) (Base6.trans meet nest pullF (carry _ _ F T (Base6.symm meet nest pullF (pullB T F (tri F (tri B F F) T) (tri F
  (tri F T T) T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest
  pullF (nest F F T T T))) (Base6.c1_of carry pullF pullB meet nest _ _ T F (Base6.c1_of carry pullF pullB meet nest _
  _ T T (Base6.symm meet nest pullF h)))) (Base6.trans meet nest pullF (nest (tri T T F) T T T F) (Base6.trans meet
  nest pullF (Base6.n23 carry pullF pullB meet nest (tri T T F) T T T F) (Base6.c3_of carry pullF pullB meet nest _ _
  (tri T T F) T h)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet
  nest _ _ T (tri F F T) h) (nest F F T T (tri F F T))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
  nest F F T T (tri F F T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F F T))) (Base6.c3_of carry pullF pullB meet nest _ _ F F
  (Base6.symm meet nest pullF (nest T T F F T))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c1_of carry pullF pullB meet
  nest _ _ F T h)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F F T) F T)))
  (Base6.trans meet nest pullF (carry _ _ F T (Base6.n23 carry pullF pullB meet nest F F F T F)) (Base6.trans meet
  nest pullF (carry _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet
  nest pullF (Base6.symm meet nest pullF eBFT)) F))) (carry _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest B F F F F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ F T (Base6.symm
  meet nest pullF (nest B F F F F))) (Base6.n23 carry pullF pullB meet nest F (tri B F F) F F T)) (Base6.trans meet
  nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F (tri B F F) (Base6.symm meet nest pullF h)) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri B F F) T T F)) (Base6.symm
  meet nest pullF (nest F (tri B F F) T T F))))))))))) (Base6.n23 carry pullF pullB meet nest F F (tri B F F) T
  T)))))))))) (Base6.symm meet nest pullF (nest B B F F B)))))))))))) (pullB B B B F (pullB B T (tri B B B) (tri F B
  B) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (pullB T F (tri (tri B B B) B T) (tri B F (tri B B B)) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.c1_of carry pullF pullB meet nest _ _ T F (nest B B B B T)) (Base6.trans meet nest pullF (nest B (tri B
  B B) T T F) (carry _ _ B F (nest B B B T T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _
  B F (Base6.n23 carry pullF pullB meet nest B B B T T)) (carry _ _ B F (Base6.symm meet nest pullF (Base6.exch_of
  carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT)) T)))) (Base6.trans meet
  nest pullF (carry _ _ B F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B B T)))
  (Base6.symm meet nest pullF (nest B F (tri B B B) T F)))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest B F B B B))) (Base6.trans meet nest pullF (carry _ _ B B (pullB T T (tri F B B) (tri T F F) (Base6.trans
  meet nest pullF (pullF F F (tri (tri F B B) T T) (tri T (tri F F T) T) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F
  (tri F B B) T T)) (Base6.symm meet nest pullF (nest F F (tri F B B) T T))) (Base6.trans meet nest pullF (Base6.c1_of
  carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) B))) (Base6.trans meet nest pullF (nest T F (tri F F
  B) T T) (carry _ _ T T (Base6.n23 carry pullF pullB meet nest F F F B T))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) T))) (Base6.symm meet nest pullF (nest T T F (tri F F
  T) T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ (tri F F T) T h) (Base6.trans meet
  nest pullF (nest F F T (tri F F T) T) (Base6.n23 carry pullF pullB meet nest F F T (tri F F T) T)))))) (Base6.symm
  meet nest pullF (nest T F F T T))))) (Base6.n23 carry pullF pullB meet nest B T F F B))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF
  (pullB F T (tri B B F) (tri F F B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (pullB T F (tri B (tri B F F) T) (tri (tri F F B) F T) (Base6.symm meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri F F B) F T T
  F) (Base6.n23 carry pullF pullB meet nest (tri F F B) F T T F)) (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ (tri F F B) F h) (Base6.trans meet nest pullF (nest F F B F (tri F F T)) (Base6.n23 carry
  pullF pullB meet nest F F B F (tri F F T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of
  carry pullF pullB meet nest _ _ F F (Base6.exch_of carry pullF pullB meet nest eBFT T)) (Base6.c3_of carry pullF
  pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T T))))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (carry _ _ F T (Base6.symm meet nest
  pullF h))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF
  (nest F T T F T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F T T) F T))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest F F (tri F T T) F T)) (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) T))))
  (Base6.trans meet nest pullF (nest B F (tri F F T) F T) (Base6.trans meet nest pullF (carry _ _ B T (Base6.n23 carry
  pullF pullB meet nest F F F T F)) (carry _ _ B T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) F)))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F
  F F))) (Base6.trans meet nest pullF (carry _ _ B T (Base6.symm meet nest pullF (nest B F F F F))) (Base6.n23 carry
  pullF pullB meet nest B (tri B F F) F F T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _
  _ B (tri B F F) (Base6.symm meet nest pullF h)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest B (tri B F F) T T F)) (Base6.symm meet nest pullF (nest B (tri B F F) T T F))))))))))
  (Base6.symm meet nest pullF (nest B B F F T))))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest B T B B F))) (Base6.trans meet nest pullF (carry _ _ B F (Base6.symm meet nest pullF (pullB T T (tri F T T)
  (tri T B B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullF T T (tri F
  (tri T T T) T) (tri (tri T B B) T T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T B
  B) T T)) (Base6.symm meet nest pullF (nest T T (tri T B B) T T))) (Base6.trans meet nest pullF (Base6.c1_of carry
  pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm
  meet nest pullF (Base6.symm meet nest pullF eFTB)) B))) (Base6.trans meet nest pullF (nest F T (tri T T B) T T)
  (carry _ _ F T (Base6.n23 carry pullF pullB meet nest T T T B T))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (carry _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet
  nest pullF (Base6.symm meet nest pullF eFTB)) T))) (Base6.symm meet nest pullF (nest F F T (tri T T T) T)))
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ (tri T T T) T (Base6.symm meet nest pullF
  h)) (Base6.trans meet nest pullF (nest T T F (tri T T T) T) (Base6.n23 carry pullF pullB meet nest T T F (tri T T T)
  T)))))))) (Base6.symm meet nest pullF (nest F T T T T))))))) (Base6.n23 carry pullF pullB meet nest B F T T F))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ B F h) (pullF T T (tri B F (tri F F T)) (tri (tri T B B) F T) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T
  (Base6.exch_of carry pullF pullB meet nest eBFT T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
  nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T T))) (Base6.c3_of carry
  pullF pullB meet nest _ _ T T (carry _ _ F T (Base6.symm meet nest pullF h))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F (tri T T F) T)) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest T T F (tri T T F) T)) (Base6.c1_of carry pullF pullB meet nest _ _ (tri T T
  F) T h)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F F T (tri T T F) T) (Base6.trans meet
  nest pullF (carry _ _ F T (Base6.exch_of carry pullF pullB meet nest eFTB F)) (carry _ _ F T (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest T T T B F))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest F T (tri T T B) F T)) (Base6.c1_of carry pullF pullB meet nest _ _ F T
  (Base6.exch_of carry pullF pullB meet nest eFTB B))) (Base6.trans meet nest pullF (nest T T (tri T B B) F T)
  (Base6.n23 carry pullF pullB meet nest T T (tri T B B) F T))))))) (Base6.trans meet nest pullF (nest T B B F T)
  (carry _ _ T T (pullB F T (tri B B F) (tri F F B) (Base6.trans meet nest pullF (pullB T F (tri (tri B B F) F T) (tri
  F F (tri B F T)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (nest (tri B B F) F T T F) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri
  B B F) F T T F) (Base6.c3_of carry pullF pullB meet nest _ _ (tri B B F) F h))) (Base6.trans meet nest pullF (nest B
  B F F (tri F F T)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B
  (tri B F F) F F T)) (carry _ _ B T (nest B F F F F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (carry _ _ B T (Base6.n23 carry pullF pullB meet nest B F F F F)) (Base6.trans meet nest pullF (carry _ _ B T
  (Base6.exch_of carry pullF pullB meet nest eBFT F)) (carry _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest F F F T F))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B F (tri F F T)
  F T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.exch_of carry pullF pullB
  meet nest eBFT T)) (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest F F F T T))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (nest F F F T T)))
  (Base6.trans meet nest pullF (nest (tri F F F) T T F T) (carry _ _ (tri F F F) T h))) (Base6.trans meet nest pullF
  (nest F F F (tri F F T) T) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F T) T)
  (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.n23 carry pullF pullB meet nest F F F T T))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest
  pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) T)))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet
  nest _ _ B F (Base6.symm meet nest pullF h))) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest B F T T F))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ F F (Base6.symm meet nest pullF (nest B F T T F))) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri B F T) T F)) (Base6.symm meet nest pullF (nest F F (tri B
  F T) T F)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F
  B F T)) (Base6.symm meet nest pullF (nest F F B F T)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (pullF F F (tri B B (tri B T T)) (tri T (tri F F B) T) (Base6.symm meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F F T (tri F F B) T)) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (nest F F T (tri F F B) T)) (Base6.c1_of carry pullF pullB meet nest _ _ (tri F F B) T (Base6.symm meet nest
  pullF h)))) (Base6.trans meet nest pullF (nest T T F (tri F F B) T) (Base6.trans meet nest pullF (carry _ _ T T
  (Base6.exch_of carry pullF pullB meet nest eTFB B)) (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest F F F B B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest T F (tri F F B) B T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T
  (Base6.exch_of carry pullF pullB meet nest eTFB B)) (nest F F (tri F B B) B T))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F B B) B T) (Base6.c3_of carry pullF
  pullB meet nest _ _ F F (nest F B B B T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _
  F F (Base6.n23 carry pullF pullB meet nest F B B B T)) (Base6.c3_of carry pullF pullB meet nest _ _ F F
  (Base6.exch_of carry pullF pullB meet nest eFBT T))))))))) (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT)) T))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B B T)) (Base6.symm meet nest pullF (nest F B
  B B T)))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TTB ~ BBT` ties `T` and `F`: `col3_TTF_FFT` at the letters renamed -/
theorem col3_TTB_BBT (h : K (tri T T B) (tri B B T)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_TTF_FFT (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB
    eBFT meet nest h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFB ~ BBF` ties `T` and `F`: `col3_TTF_FFT` at the letters renamed -/
theorem col3_FFB_BBF (h : K (tri F F B) (tri B B F)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TTF_FFT (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF meet nest in
/-- `FFT ~ BBF` ties `T` and `F` -/
theorem col3_FFT_BBF (h : K (tri F F T) (tri B B F)) : K T F :=
  have q1 : K (tri T F (tri F F F)) (tri F F (tri F B F)) := (Base6.exch_of carry pullF pullB meet nest eTFB F)
  have q2 : K (tri F T (tri T T (tri B T T))) (tri T T (tri T B (tri B T T))) := (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest T T B T T))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF
    pullB meet nest F T (tri T T B) T T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T
    T (Base6.exch_of carry pullF pullB meet nest eFTB B)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
    nest T B B T T))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T B B) T T))))))
  have q3 : K (tri F F (tri T T (tri T T T))) (tri F T (tri T T (tri B T T))) := (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest T T T T T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
    nest F F T (tri T T T) T))) (Base6.trans meet nest pullF (carry _ _ F T (Base6.exch_of carry pullF pullB meet nest
    eFTB T)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T B T T))) (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F T T (tri T B T) T))))))
  have q4 : K (tri F F (tri T T (tri T T T))) (tri B B (tri F T (tri T T T))) := (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F T T (tri T T T))) (Base6.trans meet
    nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T (tri T T T) h) (Base6.glue_of carry pullF pullB meet
    nest B B F T (tri T T T))))
  have q5 : K (tri B B (tri F T (tri T T T))) (tri B B (tri T T (tri T B T))) := (Base6.c3_of carry pullF pullB meet
    nest _ _ B B (Base6.exch_of carry pullF pullB meet nest eFTB T))
  have q6 : K (tri B B (tri T T (tri T B T))) (tri B T (tri T T (tri F B T))) := (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest T T T B T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
    nest B B T (tri T T B) T))) (Base6.trans meet nest pullF (carry _ _ B T (Base6.exch_of carry pullF pullB meet nest
    eBTF B)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F B T))) (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest B T T (tri T F B) T))))))
  have q7 : K (tri B T (tri T T (tri F B T))) (tri T T (tri T F (tri F B T))) := (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest T T F B T))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF
    pullB meet nest B T (tri T T F) B T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B
    T (Base6.exch_of carry pullF pullB meet nest eBTF F)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
    nest T F F B T))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T F F) B T))))))
  have q8 : K (tri B B T) (tri F F B) := (pullB T T (tri B B T) (tri F F B) (pullF T T (tri (tri B B T) T T) (tri (tri
    F F B) T T) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T
    (tri B B T) T T)) (Base6.trans meet nest pullF (carry _ _ T T (Base6.trans meet nest pullF (Base6.n23 carry pullF
    pullB meet nest T B B T T) (Base6.trans meet nest pullF (pullF T T (tri T B (tri B T T)) (tri T F (tri F B T))
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF q2) (Base6.symm meet nest pullF q3)) q4) q5) q6)
    q7)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F B T))))) (Base6.n23 carry pullF
    pullB meet nest T T (tri F F B) T T)))))
  have q9 : K (tri F B (tri B T F)) (tri F F (tri F B F)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F B B T F)) (Base6.trans meet nest pullF (carry _ _ F F q8) (Base6.n23
    carry pullF pullB meet nest F F F B F)))
  have q10 : K (tri B F (tri F F T)) (tri F F (tri F T T)) := (Base6.exch_of carry pullF pullB meet nest eBFT T)
  have q11 : K (tri F F (tri F T T)) (tri F B (tri B F T)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F F F T T)) (Base6.trans meet nest pullF (carry _ _ F T h) (Base6.n23 carry
    pullF pullB meet nest F B B F T)))
  have q12 : K (tri B F F) (tri F B B) := (pullB F T (tri B F F) (tri F B B) (Base6.trans meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest B F F F T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    q10 q11) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F B B F T)))))
  have q13 : K (tri B F (tri F T F)) (tri F B (tri B T F)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest B F F T F)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
    meet nest _ _ T F q12) (Base6.glue_of carry pullF pullB meet nest F B B T F)))
  have q14 : K (tri B F (tri F T F)) (tri B B (tri B F F)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest B F F T F)) (Base6.trans meet nest pullF (carry _ _ B F h) (Base6.n23 carry
    pullF pullB meet nest B B B F F)))
  have q15 : K (tri T B (tri B B F)) (tri B B (tri B F F)) := (Base6.exch_of carry pullF pullB meet nest eTBF F)
  have q16 : K (tri T B (tri F F T)) (tri T B (tri B B F)) := (Base6.c3_of carry pullF pullB meet nest _ _ T B h)
  have q17 : K (tri T B (tri F F T)) (tri T F (tri B B T)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest T B F F T)) (Base6.trans meet nest pullF (carry _ _ T T q12) (Base6.n23
    carry pullF pullB meet nest T F B B T)))
  have q18 : K (tri T F (tri B B T)) (tri T F (tri F F B)) := (Base6.c3_of carry pullF pullB meet nest _ _ T F q8)
  have q19 : K (tri B T (tri T F (tri F F F))) (tri B T (tri F F (tri F B F))) := (Base6.c3_of carry pullF pullB meet
    nest _ _ B T (Base6.exch_of carry pullF pullB meet nest eTFB F))
  have q20 : K (tri T F (tri F F B)) (tri T T (tri F F F)) := (pullB F F (tri T F (tri F F B)) (tri T T (tri F F F))
    (pullF B B (tri (tri T F (tri F F B)) F F) (tri (tri T T (tri F F F)) F F) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B (tri T F (tri F F B)) F F)) (Base6.trans
    meet nest pullF (carry _ _ B F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.trans meet nest
    pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
    meet nest F F F B F))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T F (tri F F B) F))))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF q19) (Base6.trans meet nest pullF (Base6.c3_of carry
    pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F F F)))
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T T (tri F F F) F)))))) (Base6.n23 carry
    pullF pullB meet nest B B (tri T T (tri F F F)) F F)))))
  have q21 : K F T := (pullB F F F T (pullF T T (tri F F F) (tri T F F) (Base6.trans meet nest pullF (Base6.symm meet
    nest pullF (Base6.n23 carry pullF pullB meet nest T T F F F)) (Base6.trans meet nest pullF (carry _ _ T F (pullB F
    F (tri T F F) (tri T T F) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F F F F)
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF (Base6.trans meet nest pullF q1 (Base6.symm meet nest pullF q9)) (Base6.symm meet nest pullF q13)) q14)
    (Base6.symm meet nest pullF q15)) (Base6.symm meet nest pullF q16)) q17) q18) q20) (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest T T F F F)))))) (Base6.n23 carry pullF pullB meet nest T T T F F)))))
  (Base6.symm meet nest pullF q21)

include carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest in
/-- `TTF ~ FFB` ties `T` and `F`: `col3_FFT_BBF` at the letters renamed -/
theorem col3_TTF_FFB (h : K (tri T T F) (tri F F B)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (col3_FFT_BBF (F := F) (B :=
    T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest in
/-- `TTF ~ BBT` ties `T` and `F`: `col3_FFT_BBF` at the letters renamed -/
theorem col3_TTF_BBT (h : K (tri T T F) (tri B B T)) : K T F :=
  (Base6.symm meet nest pullF (col3_FFT_BBF (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT meet
    nest h))

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `TTB ~ FFT` ties `T` and `F`: `col3_FFT_BBF` at the letters renamed -/
theorem col3_TTB_FFT (h : K (tri T T B) (tri F F T)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_FFT_BBF (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT meet nest h)))

include carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TTB ~ BBF` ties `T` and `F`: `col3_FFT_BBF` at the letters renamed -/
theorem col3_TTB_BBF (h : K (tri T T B) (tri B B F)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_FFT_BBF (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB meet nest (Base6.symm meet
    nest pullF h))))

include carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest in
/-- `FFB ~ BBT` ties `T` and `F`: `col3_FFT_BBF` at the letters renamed, and the exchange at `T` ties `F` -/
theorem col3_FFB_BBT (h : K (tri F F B) (tri B B T)) : K T F :=
  (Base6.symm meet nest pullF (collapse_third_back (F := F) (B := B) (T := T) carry pullF pullB eBTF meet nest
    (Base6.symm meet nest pullF (col3_FFT_BBF (F := B) (B := F) (T := T) carry pullF pullB (RG.Any3.of_BFT_BTF_TBF_FTB
    carry pullF pullB meet nest eBFT eBTF eTBF) eBTF eTBF eFBT eTFB meet nest (Base6.symm meet nest pullF h)))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TTB ~ BFT` ties `T` and `F` -/
theorem col3_TTB_BFT (h : K (tri T T B) (tri B F T)) : K T F :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB B B B T (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF (pullB F T (tri B B B) (tri T B B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (pullB T T (tri (tri T B B) F T) (tri T (tri T F B) B) (Base6.trans meet nest pullF (pullF T T (tri
  (tri (tri T B B) F T) T T) (tri T (tri T F B) (tri B T T)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T
  (Base6.c1_of carry pullF pullB meet nest _ _ T T (nest T B B F T))) (Base6.c3_of carry pullF pullB meet nest _ _ T T
  (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest T B B F T)))) (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c1_of carry pullF pullB meet nest _ _ T T
  (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF h)))) (Base6.c3_of carry pullF pullB
  meet nest _ _ T T (nest T B (tri T T B) T T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest T B (tri T T B) T T))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T B (tri (tri T T B) T T)))) (Base6.trans
  meet nest pullF (carry _ _ T (tri (tri T T B) T T) h) (Base6.n23 carry pullF pullB meet nest T B F T (tri (tri T T
  B) T T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of
  carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T (tri T T
  B) T T))) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (nest F T (tri T T B) T T))))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.c1_of carry pullF pullB meet
  nest _ _ T T (Base6.exch_of carry pullF pullB meet nest eFTB B))) (Base6.c3_of carry pullF pullB meet nest _ _ T B
  (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  T T T B B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _
  _ T B (nest T (tri T T B) B T T)) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.n23 carry pullF pullB meet
  nest T (tri T T B) B T T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest T B T (tri T T B) (tri B T T))) (Base6.trans meet nest pullF (carry _ _ T (tri B T T) (Base6.exch_of carry
  pullF pullB meet nest eBTF B)) (Base6.n23 carry pullF pullB meet nest T T T (tri T F B) (tri B T T))))))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri T F B) B T
  T)) (Base6.symm meet nest pullF (nest T (tri T F B) B T T))))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (pullB B T (tri T B (tri B T T)) (tri T (tri T F B) B) (Base6.symm meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T
  (Base6.n23 carry pullF pullB meet nest T T F B B)) (Base6.trans meet nest pullF (nest T T (tri F B B) B T)
  (Base6.n23 carry pullF pullB meet nest T T (tri F B B) B T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ T T (nest F B B B T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _
  T T (Base6.n23 carry pullF pullB meet nest F B B B T)) (Base6.c3_of carry pullF pullB meet nest _ _ T T
  (Base6.exch_of carry pullF pullB meet nest eFBT T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  B B B T T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T B
  (tri B B T) T)) (carry _ _ T T (Base6.exch_of carry pullF pullB meet nest eTBF T)))) (Base6.trans meet nest pullF
  (carry _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF h))) (Base6.trans meet
  nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B T T B)))
  (Base6.symm meet nest pullF (nest T B (tri B T T) B T))))))))) (Base6.c3_of carry pullF pullB meet nest _ _ T B
  (pullB T T (tri B T T) (tri T F B) (pullF T T (tri (tri B T T) T T) (tri (tri T F B) T T) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T
  (nest B T T T T)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T B (tri T T T) T)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T T B (tri T T T) T)) (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ (tri T T T) T h) (nest B F T (tri T T T) T)))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (carry _ _ B T (Base6.exch_of carry pullF pullB meet nest eFTB T)) (Base6.trans
  meet nest pullF (carry _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T B T)))
  (Base6.symm meet nest pullF (nest B T (tri T T B) T T)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ T T (Base6.exch_of carry pullF pullB meet nest eBTF B)) (Base6.trans meet nest pullF (nest T T
  (tri T F B) T T) (Base6.n23 carry pullF pullB meet nest T T (tri T F B) T T)))))))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (pullB T T
  (tri B B T) (tri T F B) (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF F F (tri (tri B B T) T T)
  (tri (tri T F B) T T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri T F B) T T)) (carry _ _ F T (Base6.symm
  meet nest pullF (pullF F F (tri (tri F B B) T T) (tri F (tri T F B) T) (Base6.symm meet nest pullF (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (nest F T F B T))) (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F F (tri F T F) B T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F
  F (tri F T F) B T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.symm meet
  nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT))
  F))) (nest B F (tri F F F) B T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest B F (tri F F F) B T) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B F
  (nest F F F B T)) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.n23 carry pullF pullB meet nest F F F B
  T)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) T)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F T F (tri F F
  T))) (Base6.symm meet nest pullF (nest B F T F (tri F F T))))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F (tri F F T) (Base6.symm meet nest
  pullF h)) (Base6.trans meet nest pullF (nest T T B F (tri F F T)) (Base6.n23 carry pullF pullB meet nest T T B F
  (tri F F T)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.exch_of carry
  pullF pullB meet nest eBFT T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T T))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T F (tri F F T) T))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (carry _ _ T T (Base6.exch_of carry pullF pullB meet nest eTFB T)) (Base6.trans meet nest pullF (carry _ _ T T
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B T))) (Base6.symm meet nest pullF (nest T
  F (tri F F B) T T)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.exch_of
  carry pullF pullB meet nest eTFB B)) (Base6.trans meet nest pullF (nest F F (tri F B B) T T) (Base6.n23 carry pullF
  pullB meet nest F F (tri F B B) T T))))))))))) (Base6.trans meet nest pullF (carry _ _ F T (nest F B B T T))
  (Base6.n23 carry pullF pullB meet nest F F (tri B B T) T T)))))))))) (Base6.exch_of carry pullF pullB meet nest eTBF
  T)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B F T))
  (Base6.symm meet nest pullF (nest B B B F T))))))))))) (pullB B B B F (pullB F T (tri B B B) (tri F B B)
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (nest B B B F T) (Base6.n23 carry pullF pullB meet nest B B B F T)) (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF h)) (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest B B T T B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ B B (pullB T T
  (tri B T T) (tri T F B) (pullF T T (tri (tri B T T) T T) (tri (tri T F B) T T) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (nest B T
  T T T)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T B (tri T T T) T))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (nest T T B (tri T T T) T)) (Base6.trans meet nest pullF (Base6.c1_of carry
  pullF pullB meet nest _ _ (tri T T T) T h) (nest B F T (tri T T T) T)))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (carry _ _ B T (Base6.exch_of carry pullF pullB meet nest eFTB T)) (Base6.trans meet nest pullF
  (carry _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T B T))) (Base6.symm meet nest
  pullF (nest B T (tri T T B) T T)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T
  (Base6.exch_of carry pullF pullB meet nest eBTF B)) (Base6.trans meet nest pullF (nest T T (tri T F B) T T)
  (Base6.n23 carry pullF pullB meet nest T T (tri T F B) T T)))))))) (Base6.symm meet nest pullF (pullB B T (tri B B
  (tri B T T)) (tri B (tri T F B) B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.n23 carry pullF pullB
  meet nest B T F B B)) (Base6.trans meet nest pullF (nest B T (tri F B B) B T) (Base6.n23 carry pullF pullB meet nest
  B T (tri F B B) B T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (nest F B B B
  T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.n23 carry pullF pullB meet
  nest F B B B T)) (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.exch_of carry pullF pullB meet nest eFBT
  T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B T T))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T B (tri B B T) T)) (carry _ _ B T
  (Base6.exch_of carry pullF pullB meet nest eTBF T)))) (Base6.trans meet nest pullF (carry _ _ B T (Base6.c3_of carry
  pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF (carry _ _ B T
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B T T B))) (Base6.symm meet nest pullF (nest B
  B (tri B T T) B T)))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT)) T)) (Base6.c3_of carry pullF pullB
  meet nest _ _ F B (pullB T T (tri B B T) (tri T F B) (pullF F F (tri (tri B B T) T T) (tri (tri T F B) T T)
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F F (tri B B T) T T)) (carry _ _ F T (pullF F F (tri F (tri B B T) T) (tri (tri F T F) B T) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of
  carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (nest F B B T T))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F F (tri F B B) T T))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (nest F F (tri F B B) T T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eTFB)) B))) (nest T F (tri F F B) T T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (carry _ _ T T (Base6.n23 carry pullF pullB meet nest F F F B T)) (Base6.trans meet nest pullF (carry _ _ T T
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eTFB)) T))) (Base6.n23 carry pullF pullB meet nest T T F (tri F F T) T))) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest F F F T T)) (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry
  pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) T))) (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest T T B F (tri F F T))))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T T B F (tri F F T))) (Base6.trans
  meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F (tri F F T) h) (nest B F T F (tri F F T))))
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F T F (tri F F T)) (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.exch_of carry pullF pullB meet nest eTFB T))
  (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  F F F B T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _
  _ B F (Base6.symm meet nest pullF (nest F F F B T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B F (tri F F F) B T)) (Base6.symm meet nest pullF (nest B F (tri F F F) B
  T)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.exch_of carry pullF pullB
  meet nest eBFT F)) (Base6.trans meet nest pullF (nest F F (tri F T F) B T) (Base6.n23 carry pullF pullB meet nest F
  F (tri F T F) B T))))))))) (Base6.trans meet nest pullF (carry _ _ F T (nest F T F B T)) (Base6.n23 carry pullF
  pullB meet nest F F (tri T F B) T T))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF (pullB T T (tri B T T)
  (tri T F B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullF T T (tri B
  (tri T T T) T) (tri (tri T F B) T T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T F
  B) T T)) (Base6.symm meet nest pullF (nest T T (tri T F B) T T))) (Base6.trans meet nest pullF (Base6.c1_of carry
  pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm
  meet nest pullF (Base6.symm meet nest pullF eBTF)) B))) (Base6.trans meet nest pullF (nest B T (tri T T B) T T)
  (carry _ _ B T (Base6.n23 carry pullF pullB meet nest T T T B T))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (carry _ _ B T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet
  nest pullF (Base6.symm meet nest pullF eFTB)) T))) (Base6.symm meet nest pullF (nest B F T (tri T T T) T)))
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ (tri T T T) T (Base6.symm meet nest pullF
  h)) (Base6.trans meet nest pullF (nest T T B (tri T T T) T) (Base6.n23 carry pullF pullB meet nest T T B (tri T T T)
  T)))))))) (Base6.symm meet nest pullF (nest B T T T T))))))) (pullB B T (tri F B (tri B T T)) (tri F T (tri F B B))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B T T))) (Base6.trans
  meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF (nest F B B T T)))
  (nest (tri F B B) T T B T))) (Base6.trans meet nest pullF (carry _ _ (tri F B B) T h) (Base6.trans meet nest pullF
  (nest F B B (tri B F T) T) (carry _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) T)))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.n23 carry pullF pullB meet nest F T B (tri B B T) T) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.n23 carry pullF pullB meet nest B B B T T)) (Base6.c3_of
  carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT)) T))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F B B B T))) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (nest F B B B
  T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T (tri F B
  B) B T)) (Base6.symm meet nest pullF (nest F T (tri F B B) B T)))))))) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F T F B B)) (carry _ _ F B (Base6.symm meet nest pullF (pullB T T
  (tri B T T) (tri T F B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullF
  T T (tri B (tri T T T) T) (tri (tri T F B) T T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest T T (tri T F B) T T)) (Base6.symm meet nest pullF (nest T T (tri T F B) T T))) (Base6.trans meet nest
  pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
  meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF)) B))) (Base6.trans meet nest pullF (nest B T
  (tri T T B) T T) (carry _ _ B T (Base6.n23 carry pullF pullB meet nest T T T B T))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ B T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFTB)) T))) (Base6.symm meet nest pullF (nest B F T (tri T T
  T) T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ (tri T T T) T (Base6.symm meet
  nest pullF h)) (Base6.trans meet nest pullF (nest T T B (tri T T T) T) (Base6.n23 carry pullF pullB meet nest T T B
  (tri T T T) T)))))))) (Base6.symm meet nest pullF (nest B T T T T))))))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.n23 carry pullF pullB meet nest F B T T B) (Base6.c3_of carry pullF pullB meet nest _ _ F B
  h)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B F T))
  (Base6.symm meet nest pullF (nest F B B F T)))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TTF ~ FBT` ties `T` and `F`: `col3_TTB_BFT` at the letters renamed -/
theorem col3_TTF_FBT (h : K (tri T T F) (tri F B T)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_TTB_BFT (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB
    eBFT meet nest h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TFB ~ BBT` ties `T` and `F`: `col3_TTB_BFT` at the letters renamed -/
theorem col3_TFB_BBT (h : K (tri T F B) (tri B B T)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (col3_TTB_BFT (F := F) (B :=
    T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TBF ~ FFT` ties `T` and `F`: `col3_TTB_BFT` at the letters renamed -/
theorem col3_TBF_FFT (h : K (tri T B F) (tri F F T)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TTB_BFT (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest (Base6.symm
    meet nest pullF h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FTB ~ BBF` ties `T` and `F`: `col3_TTB_BFT` at the letters renamed -/
theorem col3_FTB_BBF (h : K (tri F T B) (tri B B F)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_TTB_BFT (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest (Base6.symm
    meet nest pullF h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFB ~ BTF` ties `T` and `F`: `col3_TTB_BFT` at the letters renamed -/
theorem col3_FFB_BTF (h : K (tri F F B) (tri B T F)) : K T F :=
  (Base6.symm meet nest pullF (col3_TTB_BFT (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFB ~ BTB` ties `T` and `F` -/
theorem col3_FFB_BTB (h : K (tri F F B) (tri B T B)) : K T F :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB B F B T (Base6.symm meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (pullB B B (tri T B F) (tri T T T) (pullF B B (tri (tri T B F) B B)
  (tri (tri T T T) B B) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B (tri T B F) B B)) (carry _ _ B B (pullF B B (tri B (tri T B F) B) (tri
  (tri B T T) T B) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (nest B T B F B)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B (tri B T B) F B))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest B B (tri B T B) F B)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eFBT)) B))) (nest F B (tri B B B) F B)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F B (tri B B B) F B) (Base6.c3_of carry pullF
  pullB meet nest _ _ F B (nest B B B F B))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _
  F B (Base6.n23 carry pullF pullB meet nest B B B F B)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
  meet nest _ _ F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF
  (Base6.symm meet nest pullF eTBF)) B))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B T B
  (tri B B B))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _
  F (tri B B B) (Base6.symm meet nest pullF h)) (Base6.n23 carry pullF pullB meet nest F F F B (tri B B B)))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.exch_of carry pullF pullB meet
  nest eFBT B)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest B B B T B))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F F B (tri B B T) B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ F B
  (Base6.exch_of carry pullF pullB meet nest eFBT T)) (Base6.trans meet nest pullF (carry _ _ F B (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest B B B T T))) (Base6.symm meet nest pullF (nest F B (tri B B T) T
  B)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.exch_of carry pullF pullB
  meet nest eFBT T)) (Base6.trans meet nest pullF (nest B B (tri B T T) T B) (Base6.n23 carry pullF pullB meet nest B
  B (tri B T T) T B))))))))) (Base6.trans meet nest pullF (carry _ _ B B (nest B T T T B)) (Base6.n23 carry pullF
  pullB meet nest B B (tri T T T) B B))))) (Base6.symm meet nest pullF (pullB F B (tri B T B) (tri T T T) (Base6.symm
  meet nest pullF (Base6.symm meet nest pullF (pullF B B (tri (tri B T B) F B) (tri (tri T T T) F B) (Base6.symm meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (nest T T T F B)) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.n23 carry pullF pullB meet nest T T T F B)) (Base6.c3_of
  carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF)) B))))) (Base6.trans meet nest pullF (Base6.c3_of
  carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T T T B)))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (nest B T
  T T B))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B (tri B T T) T B))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B B (tri B T T) T B)) (Base6.trans
  meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.exch_of carry
  pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT)) T))) (nest F B (tri B B T) T
  B))) (Base6.trans meet nest pullF (carry _ _ F B (Base6.n23 carry pullF pullB meet nest B B B T T)) (Base6.trans
  meet nest pullF (carry _ _ F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm
  meet nest pullF (Base6.symm meet nest pullF eFBT)) T))) (Base6.n23 carry pullF pullB meet nest F F B (tri B B T)
  B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ F F (Base6.n23 carry pullF pullB meet nest B B B T B)) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT)) B))) (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F F F B (tri B B B))))) (Base6.trans meet nest pullF (carry _ _ F (tri B B B) h)
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F B T B (tri B B B)) (Base6.c3_of carry pullF
  pullB meet nest _ _ F B (Base6.exch_of carry pullF pullB meet nest eTBF B))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest B B B F B))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F
  B (Base6.symm meet nest pullF (nest B B B F B))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  F B (tri B B B) F B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest
  F B (tri B B B) F B)) (Base6.c1_of carry pullF pullB meet nest _ _ F B (Base6.exch_of carry pullF pullB meet nest
  eFBT B))) (Base6.trans meet nest pullF (nest B B (tri B T B) F B) (Base6.n23 carry pullF pullB meet nest B B (tri B
  T B) F B))))))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB F B (tri B F F) (tri B T B)
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB T B (tri B F (tri F F
  B)) (tri (tri B T B) F B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.c1_of carry pullF pullB meet
  nest _ _ F B (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF (nest (tri F F B) F B T B) (Base6.n23
  carry pullF pullB meet nest (tri F F B) F B T B))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
  nest _ _ (tri F F B) F (Base6.symm meet nest pullF h)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
  meet nest _ _ F (tri F F B) h) (nest B T B F (tri F F B))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.n23 carry pullF pullB meet nest B T B F (tri F F B)) (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ B T (Base6.exch_of carry pullF pullB meet nest eBFT B)) (Base6.c3_of carry pullF pullB
  meet nest _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T B))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T
  F (tri F F T) B)) (carry _ _ B B (Base6.exch_of carry pullF pullB meet nest eTFB T))) (Base6.trans meet nest pullF
  (carry _ _ B B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B T))) (Base6.symm meet nest
  pullF (nest B F (tri F F B) T B))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest B F F F B)) (Base6.symm meet nest pullF (nest B F F F B))))))) (Base6.trans meet nest pullF
  (pullB F B (tri B F F) (tri F T F) (Base6.trans meet nest pullF (pullF F F (tri (tri B F F) F B) (tri F T (tri F F
  B)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (nest B F F F B)) (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F F B (tri F F F) B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F
  F B (tri F F F) B)) (Base6.c1_of carry pullF pullB meet nest _ _ (tri F F F) B h))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest B T B (tri F F F) B) (Base6.n23 carry pullF pullB meet nest B T B (tri F F F) B))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.n23 carry pullF pullB meet nest
  B F F F B)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.exch_of carry pullF
  pullB meet nest eBFT B)) (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F F F T B))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T F (tri F F T) B)) (carry _ _
  B B (Base6.exch_of carry pullF pullB meet nest eTFB T))) (Base6.trans meet nest pullF (carry _ _ B B (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B T))) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest B F (tri F F B) T B)) (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.exch_of carry pullF
  pullB meet nest eBFT B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
  meet nest _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T B))) (nest F (tri F F
  T) B T B)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri F F T) B T B) (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F (tri F F T) (Base6.symm meet nest pullF h))
  (Base6.n23 carry pullF pullB meet nest F F F T (tri F F B)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest F T F F B)) (Base6.symm meet nest pullF (nest F T F F B)))))
  (Base6.symm meet nest pullF (pullB T T (tri B B F) (tri F T F) (Base6.symm meet nest pullF (Base6.symm meet nest
  pullF (pullF T T (tri (tri B B F) T T) (tri (tri F T F) T T) (Base6.symm meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri F T
  F) T T)) (carry _ _ T T (Base6.symm meet nest pullF (pullF T T (tri (tri T B B) F T) (tri T (tri F T F) T)
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (nest T F
  T F T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T F T) F T))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (nest T T (tri T F T) F T)) (Base6.trans meet nest pullF (Base6.c1_of carry
  pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm
  meet nest pullF (Base6.symm meet nest pullF eBTF)) T))) (nest B T (tri T T T) F T)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B T (tri T T T) F T) (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (nest T T T F T)) (Base6.c3_of carry pullF pullB meet nest _
  _ B T (Base6.n23 carry pullF pullB meet nest T T T F T)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ B T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eBTF)) T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest B T B T (tri T T T))) (Base6.symm meet nest pullF (nest B T B T (tri T T T)))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ T (tri T T T) (Base6.symm meet nest pullF h)) (Base6.trans meet nest pullF (nest F F B T (tri T
  T T)) (Base6.n23 carry pullF pullB meet nest F F B T (tri T T T)))) (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ F F (Base6.exch_of carry pullF pullB meet nest eBTF T)) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  T T T F T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T (tri T T F) T)))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ F T (Base6.exch_of carry pullF pullB meet nest
  eFTB F)) (Base6.trans meet nest pullF (carry _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest T T T B F))) (Base6.symm meet nest pullF (nest F T (tri T T B) F T)))) (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.exch_of carry pullF pullB meet nest eFTB B)) (Base6.trans
  meet nest pullF (nest T T (tri T B B) F T) (Base6.n23 carry pullF pullB meet nest T T (tri T B B) F T)))))))))))
  (Base6.trans meet nest pullF (carry _ _ T T (nest T B B F T)) (Base6.n23 carry pullF pullB meet nest T T (tri B B F)
  T T))))))))))))))) (pullB B F B F (Base6.trans meet nest pullF (pullB B B (tri B B F) (tri B T T) (pullF B B (tri
  (tri B B F) B B) (tri (tri B T T) B B) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest B B (tri B B F) B B)) (Base6.trans meet nest pullF (carry _ _ B B (pullF F B (tri B (tri B B
  F) B) (tri B (tri B T T) B) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.n23 carry pullF pullB meet nest B B B F B)) (Base6.c3_of
  carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) B)))) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F B T B (tri B B B))) (Base6.trans meet nest pullF (carry _ _ F
  (tri B B B) (Base6.symm meet nest pullF h)) (Base6.n23 carry pullF pullB meet nest F F F B (tri B B B)))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F
  (Base6.exch_of carry pullF pullB meet nest eFBT B)) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B T B)))) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri B B T) B)) (Base6.trans meet nest pullF (carry _ _ F B
  (Base6.exch_of carry pullF pullB meet nest eFBT T)) (Base6.n23 carry pullF pullB meet nest F B B (tri B T T)
  B))))))) (Base6.n23 carry pullF pullB meet nest B B (tri B T T) B B))))) (Base6.trans meet nest pullF (pullB T T
  (tri B T T) (tri F F T) (Base6.trans meet nest pullF (pullB F T (tri (tri B T T) T T) (tri F F (tri T T T))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ F T (nest B T T T T)) (Base6.c1_of carry pullF pullB meet nest _ _ F T
  (Base6.n23 carry pullF pullB meet nest B T T T T))) (Base6.trans meet nest pullF (nest B T (tri T T T) F T)
  (Base6.n23 carry pullF pullB meet nest B T (tri T T T) F T))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (nest T T T F T)) (Base6.c3_of carry pullF pullB meet nest _
  _ B T (Base6.n23 carry pullF pullB meet nest T T T F T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ B T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eBTF)) T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T
  B T (tri T T T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest B T B T (tri T T T))) (Base6.c1_of carry pullF pullB meet nest _ _ T (tri T T T)
  (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF (nest F F B T (tri T T T)) (Base6.n23 carry pullF
  pullB meet nest F F B T (tri T T T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ F F (Base6.exch_of carry pullF pullB meet nest eBTF T)) (Base6.c3_of carry pullF pullB
  meet nest _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F T)))) (Base6.trans meet
  nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (nest T T T F T)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri T T T) F
  T)) (Base6.symm meet nest pullF (nest F F (tri T T T) F T)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest F F T T T)) (Base6.symm meet nest pullF (nest F F T T T)))))
  (Base6.symm meet nest pullF (pullB B B (tri F B F) (tri F F T) (Base6.symm meet nest pullF (Base6.symm meet nest
  pullF (pullF F F (tri (tri F B F) B B) (tri (tri F F T) B B) (Base6.symm meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F F
  T) B B)) (carry _ _ F B (Base6.symm meet nest pullF (pullB T B (tri (tri F F B) F B) (tri F (tri F F T) B)
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.n23 carry pullF pullB meet nest F F F T B)) (Base6.trans
  meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.exch_of carry
  pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) B))) (nest B F (tri F F B) T
  B))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ B B (Base6.n23 carry pullF pullB meet nest
  F F F B T)) (carry _ _ B B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet
  nest pullF (Base6.symm meet nest pullF eTFB)) T)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
  nest B T F (tri F F T) B) (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.n23 carry pullF pullB meet nest F
  F F T B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _
  B T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm
  meet nest pullF eBFT)) B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest B T B F (tri F F B))) (Base6.symm meet nest pullF (nest B T B F (tri F F B))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F (tri F F B) (Base6.symm meet nest
  pullF h)) (Base6.c3_of carry pullF pullB meet nest _ _ (tri F F B) F h)) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F F B) F B T B)) (Base6.symm meet nest pullF (nest (tri
  F F B) F B T B))))))))))) (Base6.trans meet nest pullF (carry _ _ F B (nest F F B F B)) (Base6.n23 carry pullF pullB
  meet nest F F (tri F B F) B B)))))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TTF ~ FBF` ties `T` and `F`: `col3_FFB_BTB` at the letters renamed -/
theorem col3_TTF_FBF (h : K (tri T T F) (tri F B F)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_FFB_BTB (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TTB ~ BFB` ties `T` and `F`: `col3_FFB_BTB` at the letters renamed -/
theorem col3_TTB_BFB (h : K (tri T T B) (tri B F B)) : K T F :=
  (Base6.symm meet nest pullF (col3_FFB_BTB (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
    meet nest h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TFT ~ BBT` ties `T` and `F`: `col3_FFB_BTB` at the letters renamed -/
theorem col3_TFT_BBT (h : K (tri T F T) (tri B B T)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_FFB_BTB (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest (Base6.symm
    meet nest pullF h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TBT ~ FFT` ties `T` and `F`: `col3_FFB_BTB` at the letters renamed -/
theorem col3_TBT_FFT (h : K (tri T B T) (tri F F T)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (col3_FFB_BTB (F := F) (B :=
    T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FTF ~ BBF` ties `T` and `F`: `col3_FFB_BTB` at the letters renamed -/
theorem col3_FTF_BBF (h : K (tri F T F) (tri B B F)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_FFB_BTB (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB
    eBFT meet nest (Base6.symm meet nest pullF h)))))

include carry pullF pullB eBTF eFTB eTBF meet nest in
/-- `TTB ~ FBF` ties `T` and `F` -/
theorem col3_TTB_FBF (h : K (tri T T B) (tri F B F)) : K T F :=
  (Base6.symm meet nest pullF (pullB T T F T (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF B B (tri F
  T T) (tri T T T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest B B T T T)) (Base6.trans meet nest pullF (carry _ _ B T (Base6.symm meet nest pullF
  (pullB F T (tri B F T) (tri B T T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (nest B T T F T) (carry _ _ B T (Base6.symm meet nest pullF (pullB T T (tri B F B) (tri T T F) (Base6.symm
  meet nest pullF (Base6.symm meet nest pullF (pullF T T (tri (tri B F B) T T) (tri (tri T T F) T T) (Base6.symm meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest T T (tri T T F) T T)) (carry _ _ T T (Base6.symm meet nest pullF (pullF T T (tri (tri T B F) B
  T) (tri T (tri T T F) T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T
  (Base6.n23 carry pullF pullB meet nest T T T F T)) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet
  nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF))
  T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T B T (tri T
  T T))) (Base6.symm meet nest pullF (nest T T B T (tri T T T))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.c1_of carry pullF pullB meet nest _ _ T (tri T T T) h) (nest F B F T (tri T T T))) (Base6.trans meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F B F T (tri T T T)) (Base6.c3_of carry pullF pullB meet nest _ _
  F B (Base6.exch_of carry pullF pullB meet nest eFTB T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest T T T B T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B T
  (tri T T B) T))) (Base6.trans meet nest pullF (carry _ _ F T (Base6.exch_of carry pullF pullB meet nest eBTF B))
  (carry _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F B))))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F T (tri T T F) B T)) (Base6.c1_of carry
  pullF pullB meet nest _ _ B T (Base6.exch_of carry pullF pullB meet nest eFTB F))) (Base6.trans meet nest pullF
  (nest T T (tri T B F) B T) (Base6.n23 carry pullF pullB meet nest T T (tri T B F) B T)))))))))) (Base6.trans meet
  nest pullF (carry _ _ T T (nest T B F B T)) (Base6.n23 carry pullF pullB meet nest T T (tri B F B) T T)))))))))))
  (Base6.trans meet nest pullF (carry _ _ B T (pullB B B (tri B F B) (tri F T F) (Base6.trans meet nest pullF (pullF F
  F (tri (tri B F B) B B) (tri F (tri T F B) B) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F F (tri B F B) B B)) (Base6.trans meet nest pullF (carry _ _ F B (pullB F T (tri F (tri
  B F B) B) (tri F F (tri T F B)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF
  (nest F B F B B))) (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.c1_of carry pullF pullB meet nest _ _ B B
  (Base6.symm meet nest pullF h)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F T
  (nest T T B B B)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.n23 carry
  pullF pullB meet nest T T B B B)) (nest T T (tri B B B) F T)))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.n23 carry pullF pullB meet nest T T (tri B B B) F T) (Base6.c3_of carry pullF pullB meet nest _ _ T T
  (nest B B B F T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry
  pullF pullB meet nest B B B F T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eTBF)) T))) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest T B B B T))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (nest T B B B T)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T B B) B T))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest T T (tri T B B) B T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ B T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eFTB)) B))) (nest F T (tri T T B) B T)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ F T (Base6.n23 carry pullF pullB meet nest T T T B B)) (carry _ _ F T
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eFTB)) B)))) (Base6.trans meet nest pullF (carry _ _ F T (Base6.c3_of carry pullF pullB meet nest _ _ F T
  h)) (Base6.trans meet nest pullF (carry _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F
  T F B F))) (Base6.symm meet nest pullF (nest F F (tri T F B) F T))))))))) (Base6.n23 carry pullF pullB meet nest F F
  F (tri T F B) B)))) (Base6.symm meet nest pullF (nest F T F B B))))) (Base6.symm meet nest pullF (nest B F T F
  T)))))))) (Base6.n23 carry pullF pullB meet nest B B F T T)))))))))

include carry pullF pullB eBTF eFTB eTFB meet nest in
/-- `TTF ~ BFB` ties `T` and `F`: `col3_TTB_FBF` at the letters renamed -/
theorem col3_TTF_BFB (h : K (tri T T F) (tri B F B)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_TTB_FBF (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTFB meet nest
    h))))

include carry pullF pullB eFTB eBFT eTBF eFBT meet nest in
/-- `TFT ~ BBF` ties `T` and `F`: `col3_TTB_FBF` at the letters renamed -/
theorem col3_TFT_BBF (h : K (tri T F T) (tri B B F)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_TTB_FBF (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBFT meet nest (Base6.symm meet nest pullF
    h))))

include carry pullF pullB eTFB eBFT eFBT meet nest in
/-- `TBT ~ FFB` ties `T` and `F`: `col3_TTB_FBF` at the letters renamed -/
theorem col3_TBT_FFB (h : K (tri T B T) (tri F F B)) : K T F :=
  (Base6.symm meet nest pullF (col3_TTB_FBF (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFBT meet nest
    (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eTFB eTBF eFBT meet nest in
/-- `FTF ~ BBT` ties `T` and `F`: `col3_TTB_FBF` at the letters renamed -/
theorem col3_FTF_BBT (h : K (tri F T F) (tri B B T)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (col3_TTB_FBF (F := F) (B :=
    T) (T := B) carry pullF pullB eTBF eFBT eBTF meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eFTB eTFB eBFT meet nest in
/-- `FFT ~ BTB` ties `T` and `F`: `col3_TTB_FBF` at the letters renamed -/
theorem col3_FFT_BTB (h : K (tri F F T) (tri B T B)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TTB_FBF (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFTB meet nest h)))

include carry pullF pullB meet nest in
/-- `TBT ~ TBF` ties `T` and `F` -/
theorem col3_TBT_TBF (h : K (tri T B T) (tri T B F)) : K T F :=
  have q1 : K (tri T B (tri T B T)) (tri T B (tri F B T)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest T B T B T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
    meet nest _ _ B T h) (Base6.glue_of carry pullF pullB meet nest T B F B T)))
  have q2 : K F T := (pullB B T F T (pullF T B (tri F B T) (tri T B T) (Base6.symm meet nest pullF q1)))
  (Base6.symm meet nest pullF q2)

include carry pullF pullB eBTF meet nest in
/-- `TFT ~ TFB` ties `T` and `F`: `T` and `B` by the cancellation, and the exchange at `T` ties `F` -/
theorem col3_TFT_TFB (h : K (tri T F T) (tri T F B)) : K T F :=
  (Base6.symm meet nest pullF (collapse_third_back (F := F) (B := B) (T := T) carry pullF pullB eBTF meet nest
    (Base6.symm meet nest pullF (pullF T F T B h))))

include carry pullF pullB eBFT meet nest in
/-- `FTF ~ FTB` ties `T` and `F`: `F` and `B` by the cancellation, and the exchange at `F` ties `T` -/
theorem col3_FTF_FTB (h : K (tri F T F) (tri F T B)) : K T F :=
  (collapse_third_back (F := T) (B := B) (T := F) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF (pullF
    F T F B h)))

include carry pullF pullB meet nest in
/-- `FBT ~ FBF` ties `T` and `F`: `col3_TBT_TBF` at the letters renamed -/
theorem col3_FBT_FBF (h : K (tri F B T) (tri F B F)) : K T F :=
  (Base6.symm meet nest pullF (col3_TBT_TBF (F := T) (B := B) (T := F) carry pullF pullB meet nest (Base6.symm meet
    nest pullF h)))

include carry pullF pullB eBFT meet nest in
/-- `BTF ~ BTB` ties `T` and `F`: `F` and `B` by the cancellation, and the exchange at `F` ties `T` -/
theorem col3_BTF_BTB (h : K (tri B T F) (tri B T B)) : K T F :=
  (collapse_third_back (F := T) (B := B) (T := F) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF (pullF
    B T F B h)))

include carry pullF pullB eBTF meet nest in
/-- `BFT ~ BFB` ties `T` and `F`: `T` and `B` by the cancellation, and the exchange at `T` ties `F` -/
theorem col3_BFT_BFB (h : K (tri B F T) (tri B F B)) : K T F :=
  (Base6.symm meet nest pullF (collapse_third_back (F := F) (B := B) (T := T) carry pullF pullB eBTF meet nest
    (Base6.symm meet nest pullF (pullF B F T B h))))

include carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest in
/-- `FTF ~ FBB` ties `T` and `F` -/
theorem col3_FTF_FBB (h : K (tri F T F) (tri F B B)) : K T F :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB B F B T (Base6.symm meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB F F (tri B F T) (tri T B F)
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB F T (tri B F (tri T F
  F)) (tri (tri T B F) F F) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F T (nest T B
  F F F)) (nest T (tri B F F) F F T)) (Base6.trans meet nest pullF (carry _ _ T T (nest B F F F F)) (Base6.trans meet
  nest pullF (carry _ _ T T (Base6.n23 carry pullF pullB meet nest B F F F F)) (carry _ _ T T (Base6.exch_of carry
  pullF pullB meet nest eBFT F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T T
  (Base6.c3_of carry pullF pullB meet nest _ _ F F h)) (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest F F F B B)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T F (tri F F B) B
  T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.exch_of carry pullF pullB
  meet nest eTFB B)) (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.c3_of carry pullF pullB meet nest _ _ F F
  (Base6.symm meet nest pullF h))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) F))) (nest B F (tri F F F) B T))
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F (tri F F F) B T) (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ B F (nest F F F B T)) (Base6.c3_of carry pullF pullB meet nest _
  _ B F (Base6.n23 carry pullF pullB meet nest F F F B T))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
  meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) T))) (Base6.c3_of carry pullF pullB meet
  nest _ _ B F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F F T)))) (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.symm meet nest pullF (nest T F F F T))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F (tri T F F) F T)) (Base6.symm
  meet nest pullF (nest B F (tri T F F) F T)))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B F T F F)) (Base6.symm meet nest pullF (nest B F T F F))))))) (pullF F F
  (tri B F T) (tri T T T) (Base6.trans meet nest pullF (pullF F F (tri F F (tri B F T)) (tri F (tri F T T) T)
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B F T))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F B F) T)) (carry _ _
  F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm
  meet nest pullF eTFB)) F))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F T F (tri F F F) T))
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ (tri F F F) T h) (nest F B B (tri F F F)
  T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B (tri F
  F F) T) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.n23 carry pullF pullB
  meet nest B F F F T)) (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.exch_of carry pullF pullB meet nest
  eBFT T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F
  B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T T))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F B F (tri F F T) T))) (Base6.trans meet nest pullF (carry _ _ F T
  (Base6.exch_of carry pullF pullB meet nest eBFT T)) (Base6.n23 carry pullF pullB meet nest F F F (tri F T T) T))))))
  (Base6.n23 carry pullF pullB meet nest F F T T T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB
  F F (tri F B B) (tri T T T) (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF B B (tri (tri F B B) F F)
  (tri (tri T T T) F F) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B (tri T T T) F F)) (Base6.trans meet nest pullF (carry _ _ B F (Base6.symm
  meet nest pullF (pullB F T (tri B (tri F B B) F) (tri B (tri T T T) F) (Base6.symm meet nest pullF (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry
  pullF pullB meet nest _ _ F T (Base6.n23 carry pullF pullB meet nest B T T T F)) (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.exch_of carry pullF pullB meet nest eBTF F)) (nest T T (tri
  T F F) F T))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T F F) F T) (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (nest T F F F T)) (Base6.c3_of carry pullF pullB
  meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest T F F F T))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.exch_of carry pullF pullB meet nest eTFB T))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F F F B T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F
  (tri F F B) T)))) (Base6.trans meet nest pullF (carry _ _ T T (Base6.exch_of carry pullF pullB meet nest eTFB B))
  (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F
  B B))) (Base6.symm meet nest pullF (nest T F (tri F F B) B T)))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.exch_of carry pullF
  pullB meet nest eTFB B)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.c3_of
  carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF h))) (Base6.c1_of carry pullF pullB meet nest _ _ B
  T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm
  meet nest pullF eBFT)) F))))) (Base6.trans meet nest pullF (nest B F (tri F F F) B T) (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B F (tri F F F) B T) (Base6.c3_of carry pullF pullB meet nest _ _ B F (nest F
  F F B T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _
  B F (Base6.n23 carry pullF pullB meet nest F F F B T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
  meet nest _ _ B F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF
  (Base6.symm meet nest pullF eTFB)) T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F T F
  (tri F F T))))) (Base6.trans meet nest pullF (carry _ _ B (tri F F T) h) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri F B B) F F T)) (Base6.symm meet nest pullF (nest B
  (tri F B B) F F T))))))))))) (Base6.n23 carry pullF pullB meet nest B B (tri F B B) F F))))))))) (Base6.symm meet
  nest pullF (pullF B B (tri B B F) (tri F B B) (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF F B
  (tri B B (tri B B F)) (tri B B (tri F B B)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F B B B (tri F B B))) (Base6.symm meet nest pullF (nest F B B B (tri F B B))))
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B (tri F B B) (Base6.symm meet nest pullF
  h)) (Base6.c3_of carry pullF pullB meet nest _ _ (tri F T F) B (Base6.symm meet nest pullF h)))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B (tri F T F) h) (nest F B B B
  (tri F T F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri
  B B B) F T F)) (Base6.trans meet nest pullF (carry _ _ F F (nest B B B F T)) (carry _ _ F F (Base6.n23 carry pullF
  pullB meet nest B B B F T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (carry _ _ F F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eTBF)) T))) (Base6.n23 carry pullF pullB meet nest F T B (tri B B T) F))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.n23 carry pullF pullB meet nest
  B B B T F)) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT)) F))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T F B (tri B B
  F))) (Base6.symm meet nest pullF (nest F T F B (tri B B F)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ B (tri B B F) h) (Base6.trans meet nest pullF (nest F B B B (tri B B F)) (Base6.n23 carry pullF
  pullB meet nest F B B B (tri B B F)))))))))))))))))) (pullB B F B F (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (pullF B B (tri B B F) (tri F B B) (pullF F B (tri B B (tri B B F)) (tri B B (tri F B B)) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B B (tri B B F))) (Base6.symm meet nest pullF (nest F B B
  B (tri B B F)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B (tri B B F) (Base6.symm
  meet nest pullF h)) (nest F T F B (tri B B F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F T F B (tri B B F)) (Base6.c3_of carry pullF pullB meet nest _ _ F T
  (Base6.exch_of carry pullF pullB meet nest eFBT F))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
  meet nest _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B T F))) (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F T B (tri B B T) F))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (carry _ _ F F (Base6.exch_of carry pullF pullB meet nest eTBF T))
  (Base6.symm meet nest pullF (nest F B B (tri B F T) F))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
  meet nest _ _ (tri B F T) F (Base6.symm meet nest pullF h)) (Base6.n23 carry pullF pullB meet nest (tri F T F) B F T
  F))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ (tri F T
  F) B h) (Base6.c1_of carry pullF pullB meet nest _ _ B (tri F B B) h)) (Base6.trans meet nest pullF (nest F B B B
  (tri F B B)) (Base6.n23 carry pullF pullB meet nest F B B B (tri F B B)))))))) (pullB F F (tri F B B) (tri T T T)
  (Base6.trans meet nest pullF (pullF B B (tri (tri F B B) F F) (tri T (tri T T F) F) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B (tri F B B) F F)) (Base6.trans meet nest
  pullF (carry _ _ B F (pullB F T (tri B (tri F B B) F) (tri B T (tri T T F)) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ F T (carry _ _ B F (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF (Base6.c1_of
  carry pullF pullB meet nest _ _ F T (Base6.n23 carry pullF pullB meet nest B F T F F)) (nest B F (tri T F F) F T)))
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F (tri T F F) F T) (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ B F (nest T F F F T)) (Base6.c3_of carry pullF pullB meet nest _
  _ B F (Base6.n23 carry pullF pullB meet nest T F F F T))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.exch_of carry pullF pullB meet nest eTFB T))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F F F B T))) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.symm meet nest
  pullF (nest F F F B T))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest B F (tri F F F) B T)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B F (tri F F F) B T))
  (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.exch_of carry pullF pullB meet nest eBFT F))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ B T (Base6.c3_of carry pullF pullB meet nest _ _ F F h)) (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) B))) (nest T F (tri F F B) B T))) (Base6.trans
  meet nest pullF (carry _ _ T T (Base6.n23 carry pullF pullB meet nest F F F B B)) (Base6.trans meet nest pullF
  (carry _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF
  (Base6.symm meet nest pullF eTFB)) B))) (Base6.n23 carry pullF pullB meet nest T T F (tri F F B) T)))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF
  pullB meet nest F F F B T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eTFB)) T))) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest T F F F T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (nest T F F F T))) (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest T T (tri T F F) F T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T
  T (tri T F F) F T)) (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.exch_of
  carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF)) F)))))))))) (Base6.n23
  carry pullF pullB meet nest B B T (tri T T F) F)))) (Base6.symm meet nest pullF (nest T T T F F))))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (pullF F F (tri B F T) (tri T T T) (Base6.symm meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullF F F (tri F (tri F B F) T) (tri F F (tri T T T))
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  F F T T T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F
  (tri F T T) T)) (carry _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm
  meet nest pullF (Base6.symm meet nest pullF eBFT)) T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F B F (tri F F T) T) (Base6.c3_of carry pullF pullB meet nest _ _ F B
  (Base6.n23 carry pullF pullB meet nest F F F T T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
  nest _ _ F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF
  (Base6.symm meet nest pullF eBFT)) T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B F
  (tri F F T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (nest F B B F (tri F F T))) (Base6.c1_of carry pullF pullB meet nest _ _ F (tri F F T) (Base6.symm
  meet nest pullF h))) (Base6.trans meet nest pullF (nest F T F F (tri F F T)) (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F (tri T F F) F F T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry
  _ _ F T (nest T F F F F)) (carry _ _ F T (Base6.n23 carry pullF pullB meet nest T F F F F))) (Base6.trans meet nest
  pullF (carry _ _ F T (Base6.exch_of carry pullF pullB meet nest eTFB F)) (Base6.n23 carry pullF pullB meet nest F F
  F (tri F B F) T)))))))) (Base6.n23 carry pullF pullB meet nest F F B F T))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (pullB B B (tri B B B) (tri B F T) (Base6.symm meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (pullF B B (tri B (tri B B B) B) (tri (tri B F T) B B) (Base6.symm meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B (tri B F T) B
  B)) (Base6.trans meet nest pullF (carry _ _ B B (Base6.symm meet nest pullF (pullF F B (tri B B (tri B B B)) (tri B
  (tri B F T) B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B (tri B F T) B)) (carry _ _
  F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm
  meet nest pullF eTBF)) T)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F T B (tri B B T)
  B) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.n23 carry pullF pullB meet
  nest B B B T B)) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry
  pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT)) B)))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T F B (tri B
  B B))) (Base6.symm meet nest pullF (nest F T F B (tri B B B)))) (Base6.trans meet nest pullF (Base6.c1_of carry
  pullF pullB meet nest _ _ B (tri B B B) h) (Base6.trans meet nest pullF (nest F B B B (tri B B B)) (Base6.n23 carry
  pullF pullB meet nest F B B B (tri B B B)))))))))) (Base6.n23 carry pullF pullB meet nest B B B (tri B B B) B))))))
  (Base6.symm meet nest pullF (nest B B B B B)))))) (pullB T B (tri B B B) (tri F B F) (Base6.trans meet nest pullF
  (pullF F T (tri (tri B B B) T B) (tri F (tri B F T) B) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T (tri B B B) T B)) (Base6.trans meet nest
  pullF (carry _ _ F B (Base6.n23 carry pullF pullB meet nest T B B B T)) (carry _ _ F B (Base6.exch_of carry pullF
  pullB meet nest eTBF T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest F B B (tri B F T) B)) (Base6.c1_of carry pullF pullB meet nest _ _ (tri B F T) B (Base6.symm meet nest pullF
  h))) (Base6.trans meet nest pullF (nest F T F (tri B F T) B) (Base6.n23 carry pullF pullB meet nest F T F (tri B F
  T) B))))) (Base6.symm meet nest pullF (nest F B F T B)))))))))

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `TFT ~ TBB` ties `T` and `F`: `col3_FTF_FBB` at the letters renamed -/
theorem col3_TFT_TBB (h : K (tri T F T) (tri T B B)) : K T F :=
  (Base6.symm meet nest pullF (col3_FTF_FBB (F := T) (B := B) (T := F) carry pullF pullB eBFT eFTB eBTF eFBT eTBF meet
    nest h))

include carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest in
/-- `TFF ~ TBT` ties `T` and `F`: `col3_FTF_FBB` at the letters renamed -/
theorem col3_TFF_TBT (h : K (tri T F F) (tri T B T)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_FTF_FBB (F := T) (B := F) (T := B) carry pullF pullB eFBT eBTF eFTB eBFT eTFB meet nest (Base6.symm meet
    nest pullF h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF meet nest in
/-- `FTT ~ FBF` ties `T` and `F`: `col3_FTF_FBB` at the letters renamed -/
theorem col3_FTT_FBF (h : K (tri F T T) (tri F B F)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (col3_FTF_FBB (F := F) (B :=
    T) (T := B) carry pullF pullB eTBF eBFT eTFB eBTF eFTB meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest in
/-- `BTT ~ BFB` ties `T` and `F`: `col3_FTF_FBB` at the letters renamed -/
theorem col3_BTT_BFB (h : K (tri B T T) (tri B F B)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_FTF_FBB (F := B) (B := T) (T := F) carry pullF pullB eTFB eFBT eTBF eFTB eBTF meet nest (Base6.symm meet
    nest pullF h))))

include carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BTB ~ BFF` ties `T` and `F`: `col3_FTF_FBB` at the letters renamed -/
theorem col3_BTB_BFF (h : K (tri B T B) (tri B F F)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_FTF_FBB (F := B) (B := F) (T := T) carry pullF pullB eFTB eTBF eFBT eTFB eBFT
    meet nest h))))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `TFT ~ FTB` ties `T` and `F` -/
theorem col3_TFT_FTB (h : K (tri T F T) (tri F T B)) : K T F :=
  (Base6.symm meet nest pullF (pullB B F F T (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullB T B (tri F
  B F) (tri T B F) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (nest T B F T B) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T B F T B)
  (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF h)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B T F T))
  (Base6.symm meet nest pullF (nest T B T F T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest
  _ _ F T (Base6.symm meet nest pullF (pullB T T (tri B T F) (tri T B T) (Base6.symm meet nest pullF (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (pullF T T (tri B (tri T F T) T) (tri (tri T B T) T T) (Base6.symm meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T B
  T) T T)) (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (pullF T T (tri T B (tri T F T))
  (tri T (tri T B T) T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest T T T (tri T B T) T)) (carry _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFTB)) T)))) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (nest T F T (tri T T T) T)) (Base6.c1_of carry pullF pullB meet nest _ _ (tri T T T) T h)))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F T B (tri T T T) T) (Base6.n23 carry pullF pullB
  meet nest F T B (tri T T T) T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T
  (Base6.n23 carry pullF pullB meet nest B T T T T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
  nest _ _ F T (Base6.exch_of carry pullF pullB meet nest eBTF T)) (Base6.c3_of carry pullF pullB meet nest _ _ F T
  (Base6.c3_of carry pullF pullB meet nest _ _ T T h)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest T T F T B))) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest
  pullF (nest T T F T B)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest F T (tri T T F) T B)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F T (tri T T F) T B))
  (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.exch_of carry pullF pullB meet nest eFTB F))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest T T T B F))) (nest T (tri T T B) F T B)) (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T (tri T T B) F T B) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ T (tri T T B) (Base6.symm meet nest pullF h)) (Base6.n23 carry pullF pullB meet nest T T T B
  (tri T F T))))))))))) (Base6.n23 carry pullF pullB meet nest T T B (tri T F T) T)))))) (Base6.symm meet nest pullF
  (nest B T F T T))))))) (pullF B B (tri (tri B T F) F T) (tri T (tri T T T) B) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B (tri B T F) F T)) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (nest B B (tri B T F) F T)) (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT)) F)))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F B (tri B B F) F T) (carry _ _ F T (Base6.n23 carry
  pullF pullB meet nest B B B F F))) (Base6.trans meet nest pullF (carry _ _ F T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) F)))
  (Base6.symm meet nest pullF (nest F T B (tri B B F) T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ (tri B B F) T (Base6.symm meet nest pullF h)) (Base6.trans meet nest
  pullF (nest T F T (tri B B F) T) (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F
  T B B F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF
  (nest F T B B F))) (Base6.n23 carry pullF pullB meet nest T (tri F T B) B F T)) (Base6.trans meet nest pullF (carry
  _ _ T (tri B F T) (Base6.symm meet nest pullF h)) (Base6.n23 carry pullF pullB meet nest T T F T (tri B F T))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T B F T))) (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (nest F T B F T)))
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.symm meet
  nest pullF h))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest
  _ _ T T (nest T F T F T)) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest T
  F T F T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF
  pullB meet nest _ _ T F h)) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest T F F T B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (nest T F F T B)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T F F) T B))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest T T (tri T F F) T B)) (Base6.c1_of carry pullF pullB meet nest _ _ T B
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eBTF)) F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest B T (tri T T F) T B) (carry
  _ _ B B (Base6.n23 carry pullF pullB meet nest T T T F T))) (Base6.trans meet nest pullF (carry _ _ B B (Base6.symm
  meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF
  eBTF)) T))) (Base6.n23 carry pullF pullB meet nest B B T (tri T T T) B)))))))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB T T (tri (tri F T B) T T) (tri T (tri T T T) B)
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T (tri T T T) B T T)
  (Base6.trans meet nest pullF (carry _ _ T T (nest T T T B T)) (carry _ _ T T (Base6.n23 carry pullF pullB meet nest
  T T T B T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFTB)) T)))
  (Base6.symm meet nest pullF (nest T F T (tri T T T) T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
  meet nest _ _ (tri T T T) T h) (Base6.symm meet nest pullF (nest (tri F T B) T T T T)))))))) (Base6.trans meet nest
  pullF (nest F T B T T) (carry _ _ F T (Base6.symm meet nest pullF (pullB T T (tri B T F) (tri T B T) (Base6.symm
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullF T T (tri B (tri T F T) T) (tri (tri
  T B T) T T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest T T (tri T B T) T T)) (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF
  (pullF T T (tri T B (tri T F T)) (tri T (tri T B T) T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T T (tri T B T) T)) (carry _ _ T T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFTB)) T))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T F T (tri T T T) T)) (Base6.c1_of carry pullF pullB
  meet nest _ _ (tri T T T) T h))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F T B (tri T T T)
  T) (Base6.n23 carry pullF pullB meet nest F T B (tri T T T) T)) (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ F T (Base6.n23 carry pullF pullB meet nest B T T T T)) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.exch_of carry pullF pullB meet nest eBTF T)) (Base6.c3_of
  carry pullF pullB meet nest _ _ F T (Base6.c3_of carry pullF pullB meet nest _ _ T T h)))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F T B))) (Base6.c3_of carry pullF pullB meet
  nest _ _ F T (Base6.symm meet nest pullF (nest T T F T B)))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest F T (tri T T F) T B)) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest F T (tri T T F) T B)) (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.exch_of carry pullF
  pullB meet nest eFTB F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
  meet nest _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T B F))) (nest T (tri T T
  B) F T B)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri T T B) F T B) (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T (tri T T B) (Base6.symm meet nest pullF h))
  (Base6.n23 carry pullF pullB meet nest T T T B (tri T F T))))))))))) (Base6.n23 carry pullF pullB meet nest T T B
  (tri T F T) T)))))) (Base6.symm meet nest pullF (nest B T F T T))))))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.n23 carry pullF pullB meet nest F B T F T) (Base6.c3_of carry pullF pullB meet nest _ _ F B
  h)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B F T B))
  (Base6.symm meet nest pullF (nest F B F T B))))))))))))

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `TFB ~ FTF` ties `T` and `F`: `col3_TFT_FTB` at the letters renamed -/
theorem col3_TFB_FTF (h : K (tri T F B) (tri F T F)) : K T F :=
  (Base6.symm meet nest pullF (col3_TFT_FTB (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFBT eTBF meet nest
    (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `TBT ~ BTF` ties `T` and `F`: `col3_TFT_FTB` at the letters renamed -/
theorem col3_TBT_BTF (h : K (tri T B T) (tri B T F)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_TFT_FTB (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTFB eBFT meet
    nest h))))

include carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TBF ~ BTB` ties `T` and `F`: `col3_TFT_FTB` at the letters renamed -/
theorem col3_TBF_BTB (h : K (tri T B F) (tri B T B)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_TFT_FTB (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBFT eTFB meet nest (Base6.symm meet nest
    pullF h))))

include carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest in
/-- `FBT ~ BFB` ties `T` and `F`: `col3_TFT_FTB` at the letters renamed -/
theorem col3_FBT_BFB (h : K (tri F B T) (tri B F B)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (col3_TFT_FTB (F := F) (B :=
    T) (T := B) carry pullF pullB eTBF eFBT eBTF eFTB meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `FBF ~ BFT` ties `T` and `F`: `col3_TFT_FTB` at the letters renamed -/
theorem col3_FBF_BFT (h : K (tri F B F) (tri B F T)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TFT_FTB (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFTB eBTF meet nest h)))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `TFT ~ FBF` ties `T` and `F` -/
theorem col3_TFT_FBF (h : K (tri T F T) (tri F B F)) : K T F :=
  have q1 : K (tri F F (tri T F (tri F F F))) (tri F F (tri F F (tri F B F))) := (Base6.c3_of carry pullF pullB meet
    nest _ _ F F (Base6.exch_of carry pullF pullB meet nest eTFB F))
  have q2 : K (tri F F (tri F F (tri T F T))) (tri F F (tri F F (tri F B F))) := (Base6.c3_of carry pullF pullB meet
    nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F h))
  have q3 : K (tri F B (tri F F (tri F F T))) (tri F F (tri F F (tri T F T))) := (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F F F F T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
    nest F B F (tri F F F) T))) (Base6.trans meet nest pullF (carry _ _ F T (Base6.exch_of carry pullF pullB meet nest
    eBFT F)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T F T))) (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F F F (tri F T F) T))))))
  have q4 : K (tri T F (tri T F (tri F F T))) (tri F B (tri F F (tri F F T))) := (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F T F (tri F F T))) (Base6.trans meet
    nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F (tri F F T) h) (Base6.glue_of carry pullF pullB meet
    nest F B F F (tri F F T))))
  have q5 : K (tri T F (tri T F (tri F F T))) (tri T F (tri F F (tri F B T))) := (Base6.c3_of carry pullF pullB meet
    nest _ _ T F (Base6.exch_of carry pullF pullB meet nest eTFB T))
  have q6 : K (tri T F (tri F F (tri F B T))) (tri F F (tri F B (tri F B T))) := (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest F F F B T))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF
    pullB meet nest T F (tri F F F) B T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B
    T (Base6.exch_of carry pullF pullB meet nest eTFB F)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
    nest F B F B T))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F B F) B T))))))
  have q7 : K (tri F F (tri T F (tri T B T))) (tri F F (tri F B (tri F B T))) := (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
    nest T F T B T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c1_of carry
    pullF pullB meet nest _ _ B T h)) (Base6.symm meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F
    (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F B F B T))))))
  have q8 : K (tri F F F) (tri T B T) := (pullF T F (tri F F F) (tri T B T) (pullF F F (tri T F (tri F F F)) (tri T F
    (tri T B T)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF q1 (Base6.symm meet nest pullF q2))
    (Base6.symm meet nest pullF q3)) (Base6.symm meet nest pullF q4)) q5) q6) (Base6.symm meet nest pullF q7))))
  have q9 : K (tri F F (tri F B F)) (tri T B (tri T B F)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest F F F B F)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
    meet nest _ _ B F q8) (Base6.glue_of carry pullF pullB meet nest T B T B F)))
  have q10 : K (tri F T (tri T T (tri F B T))) (tri T T (tri T B (tri F B T))) := (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest T T F B T))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF
    pullB meet nest F T (tri T T F) B T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B
    T (Base6.exch_of carry pullF pullB meet nest eFTB F)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
    nest T B F B T))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T B F) B T))))))
  have q11 : K (tri F B (tri T T (tri T B T))) (tri F T (tri T T (tri F B T))) := (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest T T T B T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
    nest F B T (tri T T B) T))) (Base6.trans meet nest pullF (carry _ _ F T (Base6.exch_of carry pullF pullB meet nest
    eBTF B)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F B T))) (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F T T (tri T F B) T))))))
  have q12 : K (tri F B (tri F T (tri T T T))) (tri F B (tri T T (tri T B T))) := (Base6.c3_of carry pullF pullB meet
    nest _ _ F B (Base6.exch_of carry pullF pullB meet nest eFTB T))
  have q13 : K (tri T F (tri T T (tri T T T))) (tri F B (tri F T (tri T T T))) := (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F T T (tri T T T))) (Base6.trans meet
    nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T (tri T T T) h) (Base6.glue_of carry pullF pullB meet
    nest F B F T (tri T T T))))
  have q14 : K (tri T F (tri T T (tri T T T))) (tri T T (tri T T (tri B T T))) := (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest T T T T T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
    nest T F T (tri T T T) T))) (Base6.trans meet nest pullF (carry _ _ T T (Base6.exch_of carry pullF pullB meet nest
    eFTB T)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T B T T))) (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest T T T (tri T B T) T))))))
  have q15 : K (tri B F B) (tri T B T) := (pullB T T (tri B F B) (tri T B T) (pullF T T (tri (tri B F B) T T) (tri
    (tri T B T) T T) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T
    T (tri B F B) T T)) (Base6.trans meet nest pullF (carry _ _ T T (Base6.trans meet nest pullF (Base6.n23 carry
    pullF pullB meet nest T B F B T) (Base6.trans meet nest pullF (pullF T T (tri T B (tri F B T)) (tri T T (tri B T
    T)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF q10) (Base6.symm meet nest pullF q11)) (Base6.symm meet nest pullF q12))
    (Base6.symm meet nest pullF q13)) q14)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T B T
    T))))) (Base6.n23 carry pullF pullB meet nest T T (tri T B T) T T)))))
  have q16 : K (tri B F (tri B B F)) (tri T B (tri T B F)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest B F B B F)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
    meet nest _ _ B F q15) (Base6.glue_of carry pullF pullB meet nest T B T B F)))
  have q17 : K (tri B F B) (tri F T F) := (pullB T T (tri B F B) (tri F T F) (pullF F F (tri (tri B F B) T T) (tri
    (tri F T F) T T) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F
    F (tri B F B) T T)) (Base6.trans meet nest pullF (carry _ _ F T (Base6.trans meet nest pullF (Base6.n23 carry
    pullF pullB meet nest F B F B T) (Base6.trans meet nest pullF (pullF F F (tri F B (tri F B T)) (tri F F (tri T F
    T)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF q6) (Base6.symm meet nest pullF q5)) q4) q3)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
    nest F F T F T))))) (Base6.n23 carry pullF pullB meet nest F F (tri F T F) T T)))))
  have q18 : K (tri B F (tri B B F)) (tri F T (tri F B F)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest B F B B F)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
    meet nest _ _ B F q17) (Base6.glue_of carry pullF pullB meet nest F T F B F)))
  have q19 : K F T := (pullB F F F T (pullF F F (tri F F F) (tri T F F) (Base6.trans meet nest pullF (Base6.symm meet
    nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F)) (Base6.trans meet nest pullF (carry _ _ F F (pullB B
    F (tri F F F) (tri F T F) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F B F)
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF q9 (Base6.symm meet nest
    pullF q16)) q18) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F T F B F)))))) (Base6.n23
    carry pullF pullB meet nest F F T F F)))))
  (Base6.symm meet nest pullF q19)

include carry pullF pullB eBTF eFTB eBFT meet nest in
/-- `TFT ~ BTB` ties `T` and `F`: `col3_TFT_FBF` at the letters renamed, and the exchange at `T` ties `F` -/
theorem col3_TFT_BTB (h : K (tri T F T) (tri B T B)) : K T F :=
  (Base6.symm meet nest pullF (collapse_third_back (F := F) (B := B) (T := T) carry pullF pullB eBTF meet nest
    (col3_TFT_FBF (F := T) (B := F) (T := B) carry pullF pullB (RG.Any3.of_BFT_BTF_FTB_FBT carry pullF pullB meet nest
    eBFT eBTF eFTB) (RG.Any3.of_BFT_BTF_FTB_TBF carry pullF pullB meet nest eBFT eBTF eFTB) eBTF eFTB meet nest
    (Base6.symm meet nest pullF h))))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `TBT ~ FTF` ties `T` and `F`: `col3_TFT_FBF` at the letters renamed -/
theorem col3_TBT_FTF (h : K (tri T B T) (tri F T F)) : K T F :=
  (Base6.symm meet nest pullF (col3_TFT_FBF (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF meet nest
    (Base6.symm meet nest pullF h)))

include carry pullF pullB eTFB eTBF eFBT meet nest in
/-- `TBT ~ BFB` ties `T` and `F`: `col3_TFT_FBF` at the letters renamed, and the exchange at `B` ties `F` -/
theorem col3_TBT_BFB (h : K (tri T B T) (tri B F B)) : K T F :=
  (meet T F B (col3_TFT_FBF (F := B) (B := F) (T := T) carry pullF pullB (RG.Any3.of_FBT_TBF_TFB_FTB carry pullF pullB
    meet nest eFBT eTBF eTFB) (RG.Any3.of_FBT_TBF_TFB_BTF carry pullF pullB meet nest eFBT eTBF eTFB) eTBF eFBT meet
    nest h) (collapse_third_back (F := F) (B := T) (T := B) carry pullF pullB eTBF meet nest (col3_TFT_FBF (F := B) (B
    := F) (T := T) carry pullF pullB (RG.Any3.of_FBT_TBF_TFB_FTB carry pullF pullB meet nest eFBT eTBF eTFB)
    (RG.Any3.of_FBT_TBF_TFB_BTF carry pullF pullB meet nest eFBT eTBF eTFB) eTBF eFBT meet nest h)))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `FTF ~ BFB` ties `T` and `F`: `col3_TFT_FBF` at the letters renamed, and the exchange at `F` ties `T` -/
theorem col3_FTF_BFB (h : K (tri F T F) (tri B F B)) : K T F :=
  (collapse_third_back (F := T) (B := B) (T := F) carry pullF pullB eBFT meet nest (col3_TFT_FBF (F := F) (B := T) (T
    := B) carry pullF pullB (RG.Any3.of_BFT_BTF_FTB_TBF carry pullF pullB meet nest eBFT eBTF eFTB)
    (RG.Any3.of_BFT_BTF_FTB_FBT carry pullF pullB meet nest eBFT eBTF eFTB) eBFT eTFB meet nest (Base6.symm meet nest
    pullF h)))

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `FBF ~ BTB` ties `T` and `F`: `col3_TFT_FBF` at the letters renamed -/
theorem col3_FBF_BTB (h : K (tri F B F) (tri B T B)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TFT_FBF (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF meet nest h)))

include carry pullF pullB eBTF eFTB eTFB eFBT meet nest in
/-- `FBF ~ BTT` ties `T` and `F` -/
theorem col3_FBF_BTT (h : K (tri F B F) (tri B T T)) : K T F :=
  (Base6.symm meet nest pullF (pullB T T F T (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullB F T (tri F
  T T) (tri T T T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (nest T T T F T) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F T)
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eBTF)) T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B T T T T)) (Base6.symm meet nest pullF (nest B T T T T))) (Base6.trans meet
  nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF h)) (nest F B F T T))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F B F T T)
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF (pullB T T
  (tri B F B) (tri F T T) (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF T T (tri (tri B F B) T T)
  (tri (tri F T T) T T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri F T T) T T)) (carry _ _ T T (Base6.symm
  meet nest pullF (pullF T T (tri (tri T B F) B T) (tri T (tri F T T) T) (Base6.symm meet nest pullF (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (nest T F T T T))) (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest T T (tri T F T) T T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T
  T (tri T F T) T T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet
  nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF))
  T))) (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest B T T T T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet
  nest _ _ T T (Base6.symm meet nest pullF (nest B T T T T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ T T (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF h)))
  (Base6.c1_of carry pullF pullB meet nest _ _ T T (nest F B F T T)))) (Base6.trans meet nest pullF (Base6.c1_of carry
  pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest F B F T T)) (Base6.trans meet nest pullF (nest
  F B (tri F T T) T T) (Base6.n23 carry pullF pullB meet nest F B (tri F T T) T T))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (nest F T
  T T T)) (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.n23 carry pullF pullB meet nest F T T T T)))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.exch_of carry pullF pullB meet
  nest eFTB T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest T T T B T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F B T (tri T T B) T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ F T
  (Base6.exch_of carry pullF pullB meet nest eBTF B)) (Base6.trans meet nest pullF (carry _ _ F T (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest T T T F B))) (Base6.symm meet nest pullF (nest F T (tri T T F) B
  T)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.exch_of carry pullF pullB
  meet nest eFTB F)) (Base6.trans meet nest pullF (nest T T (tri T B F) B T) (Base6.n23 carry pullF pullB meet nest T
  T (tri T B F) B T))))))))))) (Base6.trans meet nest pullF (carry _ _ T T (nest T B F B T)) (Base6.n23 carry pullF
  pullB meet nest T T (tri B F B) T T)))))))))) (Base6.symm meet nest pullF (pullB F T (tri B B (tri T T T)) (tri F B
  (tri B F B)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F B B F B))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet
  nest _ _ F T (Base6.symm meet nest pullF (nest F B B F B))) (nest (tri F B B) F B F T))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (carry _ _ (tri F B B) T h) (nest F B B (tri B T T) T)) (Base6.trans meet nest
  pullF (carry _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eFBT)) T))) (Base6.n23 carry pullF pullB meet nest F F B (tri B B T) T))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ F F (Base6.n23 carry pullF pullB meet nest B B B T T)) (Base6.c3_of carry pullF pullB meet nest
  _ _ F F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF
  (Base6.symm meet nest pullF eFBT)) T)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F
  F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B B T))) (Base6.c3_of carry pullF pullB
  meet nest _ _ F F (Base6.symm meet nest pullF (nest F B B B T))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F B B) B T)) (Base6.symm meet
  nest pullF (nest F F (tri F B B) B T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B
  T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm
  meet nest pullF eTFB)) B))) (nest T F (tri F F B) B T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ T T (Base6.n23 carry pullF pullB meet nest F F F B B)) (Base6.trans meet
  nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet
  nest pullF (Base6.symm meet nest pullF eTFB)) B))) (Base6.n23 carry pullF pullB meet nest T T F (tri F F B) T)))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T
  (Base6.n23 carry pullF pullB meet nest F F F B T)) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet
  nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB))
  T)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T F F F T))) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm
  meet nest pullF (nest T F F F T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T F F) F T)) (Base6.symm meet
  nest pullF (nest T T (tri T F F) F T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F
  T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm
  meet nest pullF eBTF)) F))) (nest B T (tri T T F) F T))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (carry _ _ B T (Base6.n23 carry pullF pullB meet nest T T T F F)) (carry _ _ B T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF)) F))))
  (Base6.trans meet nest pullF (carry _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T T
  T F))) (Base6.symm meet nest pullF (nest B B (tri T T T) F T)))))))))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B T T T)) (carry _ _ B T
  (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B F B F T))
  (Base6.c1_of carry pullF pullB meet nest _ _ F T (pullB T T (tri B F B) (tri F T T) (pullF T T (tri (tri B F B) T T)
  (tri (tri F T T) T T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T (tri B F B) T T)) (carry _ _ T T (pullF T T (tri T (tri B F B) T) (tri
  (tri T F T) T T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (nest T B F B T)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T B F) B T))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest T T (tri T B F) B T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ B T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eFTB)) F))) (nest F T (tri T T F) B T)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ F T (Base6.n23 carry pullF pullB meet nest T T T F B)) (carry _ _ F T
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eBTF)) B)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F B T (tri T T B) T)
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.n23 carry pullF pullB meet nest
  T T T B T)) (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFTB)) T))))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F B F T (tri T T T))) (Base6.symm meet nest pullF (nest F B F T (tri T T T)))) (Base6.trans meet nest
  pullF (Base6.c1_of carry pullF pullB meet nest _ _ T (tri T T T) h) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest (tri B T T) T T T T)) (Base6.symm meet nest pullF (nest (tri B T
  T) T T T T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _
  _ T T (nest B T T T T)) (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest B T
  T T T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.exch_of carry pullF
  pullB meet nest eBTF T)) (Base6.trans meet nest pullF (nest T T (tri T F T) T T) (Base6.n23 carry pullF pullB meet
  nest T T (tri T F T) T T))))))))) (Base6.trans meet nest pullF (carry _ _ T T (nest T F T T T)) (Base6.n23 carry
  pullF pullB meet nest T T (tri F T T) T T))))))))))))))))

include carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest in
/-- `TFT ~ FBB` ties `T` and `F`: `col3_FBF_BTT` at the letters renamed -/
theorem col3_TFT_FBB (h : K (tri T F T) (tri F B B)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_FBF_BTT (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eTFB meet nest h)))

include carry pullF pullB eBTF eTFB eBFT eFBT meet nest in
/-- `TFF ~ BTB` ties `T` and `F`: `col3_FBF_BTT` at the letters renamed -/
theorem col3_TFF_BTB (h : K (tri T F F) (tri B T B)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_FBF_BTT (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eBTF meet nest (Base6.symm meet nest
    pullF h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `TBT ~ BFF` ties `T` and `F`: `col3_FBF_BTT` at the letters renamed -/
theorem col3_TBT_BFF (h : K (tri T B T) (tri B F F)) : K T F :=
  (Base6.symm meet nest pullF (col3_FBF_BTT (F := T) (B := B) (T := F) carry pullF pullB eBFT
    (RG.Any3.of_BTF_FTB_TBF_TFB carry pullF pullB meet nest eBTF eFTB eTBF) eFTB eTBF meet nest h))

include carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TBB ~ FTF` ties `T` and `F`: `col3_FBF_BTT` at the letters renamed -/
theorem col3_TBB_FTF (h : K (tri T B B) (tri F T F)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (col3_FBF_BTT (F := F) (B :=
    T) (T := B) carry pullF pullB eTBF eFBT eBFT eFTB meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `FTT ~ BFB` ties `T` and `F`: `col3_FBF_BTT` at the letters renamed -/
theorem col3_FTT_BFB (h : K (tri F T T) (tri B F B)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_FBF_BTT (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eBFT meet
    nest (Base6.symm meet nest pullF h)))))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `TFT ~ BTF` ties `T` and `F` -/
theorem col3_TFT_BTF (h : K (tri T F T) (tri B T F)) : K T F :=
  have q1 : K (tri T T (tri T F (tri T B F))) (tri T T (tri B T (tri F B F))) := (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
    nest T F T B F))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c1_of carry
    pullF pullB meet nest _ _ B F h)) (Base6.symm meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B T F B F))))))
  have q2 : K (tri B T (tri T T (tri T B F))) (tri T T (tri T F (tri T B F))) := (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest T T T B F))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF
    pullB meet nest B T (tri T T T) B F))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B
    F (Base6.exch_of carry pullF pullB meet nest eBTF T)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
    nest T F T B F))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T F T) B F))))))
  have q3 : K (tri B T (tri F T (tri T T F))) (tri B T (tri T T (tri T B F))) := (Base6.c3_of carry pullF pullB meet
    nest _ _ B T (Base6.exch_of carry pullF pullB meet nest eFTB F))
  have q4 : K (tri T F (tri T T (tri T T F))) (tri B T (tri F T (tri T T F))) := (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F T T (tri T T F))) (Base6.trans meet
    nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T (tri T T F) h) (Base6.glue_of carry pullF pullB meet
    nest B T F T (tri T T F))))
  have q5 : K (tri T F (tri T T (tri T T F))) (tri T T (tri T T (tri B T F))) := (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest T T T T F))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
    nest T F T (tri T T T) F))) (Base6.trans meet nest pullF (carry _ _ T F (Base6.exch_of carry pullF pullB meet nest
    eFTB T)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T B T F))) (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest T T T (tri T B T) F))))))
  have q6 : K (tri T T (tri T T (tri T F T))) (tri T T (tri T T (tri B T F))) := (Base6.c3_of carry pullF pullB meet
    nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T h))
  have q7 : K (tri T T (tri B T (tri T T T))) (tri T T (tri T T (tri T F T))) := (Base6.c3_of carry pullF pullB meet
    nest _ _ T T (Base6.exch_of carry pullF pullB meet nest eBTF T))
  have q8 : K (tri F B F) (tri T T T) := (pullF B T (tri F B F) (tri T T T) (pullF T T (tri B T (tri F B F)) (tri B T
    (tri T T T)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF q1)
    (Base6.symm meet nest pullF q2)) (Base6.symm meet nest pullF q3)) (Base6.symm meet nest pullF q4)) q5) (Base6.symm
    meet nest pullF q6)) (Base6.symm meet nest pullF q7))))
  have q9 : K (tri F B (tri F F T)) (tri T T (tri T F T)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest F B F F T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
    meet nest _ _ F T q8) (Base6.glue_of carry pullF pullB meet nest T T T F T)))
  have q10 : K (tri B T (tri T T T)) (tri T T (tri T F T)) := (Base6.exch_of carry pullF pullB meet nest eBTF T)
  have q11 : K (tri B F (tri B F T)) (tri B T (tri T T T)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest B F B F T)) (Base6.trans meet nest pullF (carry _ _ B T q8) (Base6.n23
    carry pullF pullB meet nest B T T T T)))
  have q12 : K (tri T F (tri F F (tri F B T))) (tri F F (tri F B (tri F B T))) := (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest F F F B T))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF
    pullB meet nest T F (tri F F F) B T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B
    T (Base6.exch_of carry pullF pullB meet nest eTFB F)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
    nest F B F B T))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F B F) B T))))))
  have q13 : K (tri T F (tri T F (tri F F T))) (tri T F (tri F F (tri F B T))) := (Base6.c3_of carry pullF pullB meet
    nest _ _ T F (Base6.exch_of carry pullF pullB meet nest eTFB T))
  have q14 : K (tri T F (tri T F (tri F F T))) (tri B T (tri F F (tri F F T))) := (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F T F (tri F F T))) (Base6.trans meet
    nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F (tri F F T) h) (Base6.glue_of carry pullF pullB meet
    nest B T F F (tri F F T))))
  have q15 : K (tri B T (tri F F (tri F F T))) (tri B F (tri F F (tri B F T))) := (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest F F F F T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
    nest B T F (tri F F F) T))) (Base6.trans meet nest pullF (carry _ _ B T (Base6.exch_of carry pullF pullB meet nest
    eTFB F)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B F
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B F T))) (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest B F F (tri F B F) T))))))
  have q16 : K (tri B F (tri F F (tri B F T))) (tri F F (tri F T (tri B F T))) := (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest F F B F T))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF
    pullB meet nest B F (tri F F B) F T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F
    T (Base6.exch_of carry pullF pullB meet nest eBFT B)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
    nest F T B F T))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F T B) F T))))))
  have q17 : K (tri B F B) (tri T B F) := (pullB T T (tri B F B) (tri T B F) (pullF F F (tri (tri B F B) T T) (tri
    (tri T B F) T T) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F
    F (tri B F B) T T)) (Base6.trans meet nest pullF (carry _ _ F T (Base6.trans meet nest pullF (Base6.n23 carry
    pullF pullB meet nest F B F B T) (Base6.trans meet nest pullF (pullF F F (tri F B (tri F B T)) (tri F T (tri B F
    T)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF q12) (Base6.symm meet nest pullF q13)) q14) q15) q16)) (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest F T B F T))))) (Base6.n23 carry pullF pullB meet nest F F (tri T B F)
    T T)))))
  have q18 : K (tri B F (tri B F T)) (tri T B (tri F F T)) := (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest B F B F T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
    meet nest _ _ F T q17) (Base6.glue_of carry pullF pullB meet nest T B F F T)))
  have q19 : K F T := (pullB B F F T (pullB F T (tri F B F) (tri T B F) (Base6.trans meet nest pullF (Base6.glue_of
    carry pullF pullB meet nest F B F F T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF (Base6.trans meet nest pullF q9 (Base6.symm meet nest pullF q10)) (Base6.symm meet nest pullF q11))
    q18) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T B F F T))))))
  (Base6.symm meet nest pullF q19)

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `TFB ~ FBF` ties `T` and `F`: `col3_TFT_BTF` at the letters renamed -/
theorem col3_TFB_FBF (h : K (tri T F B) (tri F B F)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TFT_BTF (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF meet nest (Base6.symm meet nest
    pullF h))))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `TBT ~ FTB` ties `T` and `F`: `col3_TFT_BTF` at the letters renamed -/
theorem col3_TBT_FTB (h : K (tri T B T) (tri F T B)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_TFT_BTF (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT meet
    nest h))))

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `TBF ~ BFB` ties `T` and `F`: `col3_TFT_BTF` at the letters renamed -/
theorem col3_TBF_BFB (h : K (tri T B F) (tri B F B)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (col3_TFT_BTF (F := F) (B :=
    T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `FTF ~ BFT` ties `T` and `F`: `col3_TFT_BTF` at the letters renamed -/
theorem col3_FTF_BFT (h : K (tri F T F) (tri B F T)) : K T F :=
  (Base6.symm meet nest pullF (col3_TFT_BTF (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF meet nest
    h))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `FBT ~ BTB` ties `T` and `F`: `col3_TFT_BTF` at the letters renamed -/
theorem col3_FBT_BTB (h : K (tri F B T) (tri B T B)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_TFT_BTF (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB meet nest (Base6.symm meet nest
    pullF h))))

include carry pullF pullB eFBT meet nest in
/-- `BTT ~ BTF` ties `T` and `F` -/
theorem col3_BTT_BTF (h : K (tri B T T) (tri B T F)) : K T F :=
  have q1 : K (tri F B (tri B B F)) (tri B B (tri B T F)) := (Base6.exch_of carry pullF pullB meet nest eFBT F)
  have q2 : K (tri B B (tri B T T)) (tri B B (tri B T F)) := (Base6.c3_of carry pullF pullB meet nest _ _ B B h)
  have q3 : K (tri F B (tri B B T)) (tri B B (tri B T T)) := (Base6.exch_of carry pullF pullB meet nest eFBT T)
  have q4 : K F T := (pullF B B F T (pullF F B (tri B B F) (tri B B T) (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF q1 (Base6.symm meet nest pullF q2)) (Base6.symm meet nest pullF q3))))
  (Base6.symm meet nest pullF q4)

include carry pullF pullB eBFT meet nest in
/-- `TFF ~ TFB` ties `T` and `F`: `F` and `B` by the cancellation, and the exchange at `F` ties `T` -/
theorem col3_TFF_TFB (h : K (tri T F F) (tri T F B)) : K T F :=
  (collapse_third_back (F := T) (B := B) (T := F) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF (pullF
    T F F B h)))

include carry pullF pullB eBFT meet nest in
/-- `TBF ~ TBB` ties `T` and `F`: `F` and `B` by the cancellation, and the exchange at `F` ties `T` -/
theorem col3_TBF_TBB (h : K (tri T B F) (tri T B B)) : K T F :=
  (collapse_third_back (F := T) (B := B) (T := F) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF (pullF
    T B F B h)))

include carry pullF pullB eBTF meet nest in
/-- `FTT ~ FTB` ties `T` and `F`: `T` and `B` by the cancellation, and the exchange at `T` ties `F` -/
theorem col3_FTT_FTB (h : K (tri F T T) (tri F T B)) : K T F :=
  (Base6.symm meet nest pullF (collapse_third_back (F := F) (B := B) (T := T) carry pullF pullB eBTF meet nest
    (Base6.symm meet nest pullF (pullF F T T B h))))

include carry pullF pullB eBTF meet nest in
/-- `FBT ~ FBB` ties `T` and `F`: `T` and `B` by the cancellation, and the exchange at `T` ties `F` -/
theorem col3_FBT_FBB (h : K (tri F B T) (tri F B B)) : K T F :=
  (Base6.symm meet nest pullF (collapse_third_back (F := F) (B := B) (T := T) carry pullF pullB eBTF meet nest
    (Base6.symm meet nest pullF (pullF F B T B h))))

include carry pullF pullB eTBF meet nest in
/-- `BFT ~ BFF` ties `T` and `F`: `col3_BTT_BTF` at the letters renamed -/
theorem col3_BFT_BFF (h : K (tri B F T) (tri B F F)) : K T F :=
  (Base6.symm meet nest pullF (col3_BTT_BTF (F := T) (B := B) (T := F) carry pullF pullB eTBF meet nest (Base6.symm
    meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest in
/-- `TFF ~ FTT` ties `T` and `F` -/
theorem col3_TFF_FTT (h : K (tri T F F) (tri F T T)) : K T F :=
  (Base6.symm meet nest pullF (pullB T T F T (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF F F (tri F
  T T) (tri T T T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F F T T T)) (Base6.trans meet nest pullF (carry _ _ F T (Base6.symm meet nest pullF
  (pullB T T (tri F F T) (tri F T T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF h))
  (Base6.trans meet nest pullF (nest T F F T T) (carry _ _ T T (Base6.symm meet nest pullF (pullB F F (tri B B F) (tri
  F F T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullF T T (tri B (tri B
  F F) F) (tri (tri F F T) F F) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T (tri F F T) F F)) (Base6.trans meet nest pullF (carry _ _ T F (Base6.symm
  meet nest pullF (pullB F T (tri T B (tri B F F)) (tri T (tri F F T) F) (Base6.symm meet nest pullF (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F
  T (Base6.symm meet nest pullF (nest T F F T F))) (Base6.trans meet nest pullF (nest (tri T F F) T F F T) (carry _ _
  (tri T F F) T h))) (Base6.trans meet nest pullF (nest T F F (tri F T T) T) (Base6.trans meet nest pullF (carry _ _ T
  T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm
  meet nest pullF eBFT)) T))) (Base6.n23 carry pullF pullB meet nest T B F (tri F F T) T)))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.n23 carry pullF pullB
  meet nest F F F T T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet
  nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT))
  T))) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest B F F F T))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet
  nest pullF (nest B F F F T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest T B (tri B F F) F T)) (Base6.symm meet nest pullF (nest T B (tri B F F) F T)))))))))) (Base6.n23 carry
  pullF pullB meet nest T T B (tri B F F) F)))))) (Base6.symm meet nest pullF (nest B B F F F))))))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T B B F T)) (Base6.c1_of carry pullF
  pullB meet nest _ _ F T (Base6.symm meet nest pullF (pullB T T (tri B T T) (tri T B B) (Base6.symm meet nest pullF
  (Base6.symm meet nest pullF (pullF T T (tri (tri B T T) T T) (tri (tri T B B) T T) (Base6.symm meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest T T (tri T B B) T T)) (carry _ _ T T (Base6.symm meet nest pullF (pullF T T (tri (tri T B T) T T) (tri T
  (tri T B B) T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri T B B) T))
  (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFTB)) B))) (Base6.n23 carry pullF pullB meet nest T F T
  (tri T T B) T))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest
  _ _ T F (Base6.n23 carry pullF pullB meet nest T T T B T)) (Base6.c3_of carry pullF pullB meet nest _ _ T F
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eFTB)) T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest T F F T (tri T T T))) (Base6.symm meet nest pullF (nest T F F T (tri T T T)))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T (tri T T T)
  h) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F T T) T T T T))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest (tri F T T) T T T T)) (Base6.c1_of carry pullF pullB meet nest _ _ T T (nest
  F T T T T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _
  T T (Base6.n23 carry pullF pullB meet nest F T T T T)) (Base6.c1_of carry pullF pullB meet nest _ _ T T
  (Base6.exch_of carry pullF pullB meet nest eFTB T))) (Base6.trans meet nest pullF (nest T T (tri T B T) T T)
  (Base6.n23 carry pullF pullB meet nest T T (tri T B T) T T)))))))))) (Base6.trans meet nest pullF (carry _ _ T T
  (nest T B T T T)) (Base6.n23 carry pullF pullB meet nest T T (tri B T T) T T))))))))))) (Base6.trans meet nest pullF
  (pullB T T (tri (tri B T T) F T) (tri F B (tri B B T)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri B T T) F T T T) (Base6.trans meet nest pullF
  (carry _ _ (tri B T T) T (Base6.symm meet nest pullF h)) (Base6.symm meet nest pullF (nest (tri B T T) T F F T))))
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F T (nest B T T T F)) (Base6.trans meet
  nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.n23 carry pullF pullB meet nest B T T T F))
  (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.exch_of carry pullF pullB meet nest eBTF F))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (nest T T (tri T F F) F T) (Base6.trans meet nest pullF (Base6.n23
  carry pullF pullB meet nest T T (tri T F F) F T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (nest T F F F
  T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T
  (Base6.n23 carry pullF pullB meet nest T F F F T)) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.exch_of
  carry pullF pullB meet nest eTFB T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B T))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T F (tri F F B) T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (carry _ _ T T (Base6.exch_of carry pullF pullB meet nest eTFB B)) (Base6.trans
  meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B B)))
  (Base6.symm meet nest pullF (nest T F (tri F F B) B T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.exch_of carry pullF pullB meet nest eTFB B)) (nest F F (tri
  F B B) B T)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F B B) B T) (Base6.c3_of
  carry pullF pullB meet nest _ _ F F (nest F B B B T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.n23 carry pullF pullB meet nest F B B B T)) (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.exch_of carry pullF pullB meet nest eFBT T))
  (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  B B B T T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F F B (tri B B T) T)) (carry _ _ F T (Base6.exch_of carry pullF pullB meet nest eFBT
  T))) (Base6.trans meet nest pullF (carry _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  B B B T T))) (Base6.symm meet nest pullF (nest F B (tri B B T) T T)))))))) (Base6.c3_of carry pullF pullB meet nest
  _ _ F B (pullB T T (tri B B T) (tri T T F) (Base6.trans meet nest pullF (pullB F T (tri (tri B B T) T T) (tri T T
  (tri F T T)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of
  carry pullF pullB meet nest _ _ F T (nest B B T T T)) (nest B (tri B T T) T F T)) (Base6.trans meet nest pullF
  (carry _ _ B T (nest B T T T F)) (carry _ _ B T (Base6.n23 carry pullF pullB meet nest B T T T F)))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (carry _ _ B T (Base6.exch_of carry pullF pullB meet nest eBTF F))
  (carry _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F F)))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (nest B T (tri T T F) F T)) (Base6.trans meet nest pullF (Base6.c1_of carry
  pullF pullB meet nest _ _ F T (Base6.exch_of carry pullF pullB meet nest eBTF F)) (Base6.c1_of carry pullF pullB
  meet nest _ _ F T (Base6.c3_of carry pullF pullB meet nest _ _ T T h))))))) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F T T)) (Base6.symm meet nest pullF (nest T T F T
  T))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest F B T T F)) (Base6.trans meet nest pullF (carry _ _ F F (pullB T T (tri B T T) (tri T B B)
  (pullF T T (tri (tri B T T) T T) (tri (tri T B B) T T) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T (tri B T T) T T)) (Base6.trans meet nest pullF (carry _ _ T T (pullF T T
  (tri T (tri B T T) T) (tri T (tri T B B) T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest
  pullF (nest T B T T T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T B T) T T)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T T (tri T B T) T T)) (Base6.c1_of carry pullF pullB
  meet nest _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF
  (Base6.symm meet nest pullF eFTB)) T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of
  carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T T T T)))
  (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (nest F T T T T)))) (Base6.trans meet
  nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.c1_of carry pullF pullB meet nest _ _ T T
  (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T (nest
  T F F T T)) (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest T F F T T))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T F (tri F T T) T T)
  (Base6.n23 carry pullF pullB meet nest T F (tri F T T) T T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ T F (nest F T T T T)) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.n23 carry pullF
  pullB meet nest F T T T T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ T F (Base6.exch_of carry pullF pullB meet nest eFTB T)) (Base6.c3_of carry pullF pullB meet nest
  _ _ T F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T B T)))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F T (tri T T B) T)) (Base6.trans meet
  nest pullF (carry _ _ T T (Base6.exch_of carry pullF pullB meet nest eFTB B)) (Base6.n23 carry pullF pullB meet nest
  T T T (tri T B B) T)))))))) (Base6.n23 carry pullF pullB meet nest T T (tri T B B) T T)))))) (Base6.n23 carry pullF
  pullB meet nest F T B B F))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ F T (pullB F F (tri B B F) (tri F F T) (Base6.trans meet nest pullF (pullF T T (tri (tri B B F)
  F F) (tri F (tri F T F) F) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest T T (tri B B F) F F)) (Base6.trans meet nest pullF (carry _ _ T F (pullB F T (tri T (tri B B F) F) (tri T
  F (tri F T F)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of
  carry pullF pullB meet nest _ _ F T (Base6.n23 carry pullF pullB meet nest T B B F F)) (Base6.trans meet nest pullF
  (nest T B (tri B F F) F T) (Base6.n23 carry pullF pullB meet nest T B (tri B F F) F T))) (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (nest B F F F T)) (Base6.trans meet nest pullF (Base6.c3_of
  carry pullF pullB meet nest _ _ T B (Base6.n23 carry pullF pullB meet nest B F F F T)) (Base6.c3_of carry pullF
  pullB meet nest _ _ T B (Base6.exch_of carry pullF pullB meet nest eBFT T))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F F F T T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest T B F (tri F F T) T)) (carry _ _ T T (Base6.exch_of carry pullF pullB meet nest eBFT T))))
  (Base6.trans meet nest pullF (carry _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest
  pullF h))) (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest F F T F F))) (Base6.symm meet nest pullF (nest T F (tri F T F) F T)))))))) (Base6.n23 carry pullF pullB meet
  nest T T F (tri F T F) F)))) (Base6.symm meet nest pullF (nest F F T F F))))) (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F T F F T))) (Base6.trans meet nest pullF (carry _ _ F T h) (Base6.symm meet nest pullF
  (nest F F T T T)))))))))) (Base6.n23 carry pullF pullB meet nest F F F T T)))))))))

include carry pullF pullB eBTF eFTB eBFT eTBF eFBT meet nest in
/-- `TBB ~ BTT` ties `T` and `F`: `col3_TFF_FTT` at the letters renamed -/
theorem col3_TBB_BTT (h : K (tri T B B) (tri B T T)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_TFF_FTT (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eBFT
    meet nest h))))

include carry pullF pullB eBTF eTFB eBFT eTBF eFBT meet nest in
/-- `FBB ~ BFF` ties `T` and `F`: `col3_TFF_FTT` at the letters renamed -/
theorem col3_FBB_BFF (h : K (tri F B B) (tri B F F)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TFF_FTT (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eBTF meet nest h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TFF ~ FBT` ties `T` and `F` -/
theorem col3_TFF_FBT (h : K (tri T F F) (tri F B T)) : K T F :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB B B B T (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF (pullB F F (tri B B B) (tri T B B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (nest T B B F F) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T B B F F)
  (Base6.c3_of carry pullF pullB meet nest _ _ T B (pullB T T (tri B F F) (tri F T B) (pullF F F (tri (tri B F F) T T)
  (tri (tri F T B) T T) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest F F (tri B F F) T T)) (Base6.trans meet nest pullF (carry _ _ F T (pullF F F (tri F (tri B F F) T) (tri F (tri
  F T B) T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (nest F B F F T)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F B F) F T))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest F F (tri F B F) F T)) (Base6.c1_of carry pullF pullB meet nest _ _ F T
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eTFB)) F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
  meet nest _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F F F))) (Base6.c1_of carry
  pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (nest T F F F F)))) (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.c1_of carry pullF pullB meet nest _ _ F F h)) (Base6.trans
  meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F T (nest F B T F F)) (Base6.c1_of carry pullF pullB
  meet nest _ _ F T (Base6.n23 carry pullF pullB meet nest F B T F F)))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (nest F B (tri T F F) F T) (Base6.n23 carry pullF pullB meet nest F B
  (tri T F F) F T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (nest T F F F T))
  (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.n23 carry pullF pullB meet nest T F F F T)))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.exch_of carry
  pullF pullB meet nest eTFB T)) (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F F F B T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F B F (tri F F B) T)) (Base6.trans meet nest pullF (carry _ _ F T
  (Base6.exch_of carry pullF pullB meet nest eBFT B)) (Base6.n23 carry pullF pullB meet nest F F F (tri F T B)
  T)))))))) (Base6.n23 carry pullF pullB meet nest F F (tri F T B) T T)))))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (pullF T T (tri T B (tri F T B)) (tri T (tri T B B) B) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B F T B))) (Base6.c3_of
  carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (nest T B F T B)))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T B F) T B)) (Base6.symm meet nest pullF
  (nest T T (tri T B F) T B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eFTB)) F))) (nest F T (tri T T F) T B)) (Base6.trans meet nest pullF (carry _ _ F
  B (Base6.n23 carry pullF pullB meet nest T T T F T)) (Base6.trans meet nest pullF (carry _ _ F B (Base6.symm meet
  nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF))
  T))) (Base6.symm meet nest pullF (nest F B T (tri T T T) B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ (tri T T T) B (Base6.symm meet nest
  pullF h)) (nest T F F (tri T T T) B)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F (tri
  T T T) B) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.n23 carry pullF pullB meet nest F T T T B))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F
  (Base6.exch_of carry pullF pullB meet nest eFTB B)) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T B B)))) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest T F T (tri T T B) B)) (Base6.trans meet nest pullF (carry _ _ T B
  (Base6.exch_of carry pullF pullB meet nest eFTB B)) (Base6.n23 carry pullF pullB meet nest T T T (tri T B B)
  B))))))) (Base6.symm meet nest pullF (pullB T T (tri B B (tri B F F)) (tri T (tri T B B) B) (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF (pullF F F (tri (tri B B (tri B F F)) T T) (tri (tri T (tri T B B) B) T T)
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
  meet nest _ _ F F (nest T (tri T B B) B T T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest
  _ _ F F (carry _ _ T T (nest T B B B T))) (Base6.c3_of carry pullF pullB meet nest _ _ F F (carry _ _ T T (Base6.n23
  carry pullF pullB meet nest T B B B T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of
  carry pullF pullB meet nest _ _ F F (carry _ _ T T (Base6.exch_of carry pullF pullB meet nest eTBF T))) (Base6.c3_of
  carry pullF pullB meet nest _ _ F F (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest B B B F T))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet
  nest pullF (nest T B (tri B B F) T T))) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c1_of carry pullF
  pullB meet nest _ _ T T (Base6.exch_of carry pullF pullB meet nest eTBF F))))))))))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B F F)) (Base6.symm meet nest pullF (nest B B
  B F F))))))))))) (pullB B F B F (pullB F F (tri B B F) (tri F B F) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (pullB T T (tri (tri B B F) F F) (tri B F (tri F F T)) (Base6.trans meet nest pullF (pullF T T (tri (tri
  (tri B B F) F F) T T) (tri B (tri F F (tri F T T)) T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c1_of carry pullF pullB meet nest _ _ T T (nest B B F F F)))
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (nest B (tri B F F) F T T))) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (carry _ _ B T (nest B F F F T))) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (carry _ _ B T (Base6.n23 carry pullF pullB meet nest B F F F T)))
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (carry _ _ B T (Base6.exch_of carry pullF pullB meet nest eBFT
  T))))))) (Base6.trans meet nest pullF (carry _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest F F F T T))) (Base6.symm meet nest pullF (nest B F (tri F F T) T T))))) (Base6.exch_of carry pullF pullB meet
  nest eBFT T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (pullB B B (tri F T T)
  (tri T B F) (Base6.trans meet nest pullF (pullB B T (tri (tri F T T) B B) (tri T B (tri F B B)) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry
  pullF pullB meet nest _ _ B T (nest F T T B B)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet
  nest _ _ B T (Base6.n23 carry pullF pullB meet nest F T T B B)) (nest F T (tri T B B) B T))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F T (tri T B B) B T) (Base6.c3_of carry
  pullF pullB meet nest _ _ F T (nest T B B B T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
  nest _ _ F T (Base6.n23 carry pullF pullB meet nest T B B B T)) (Base6.c3_of carry pullF pullB meet nest _ _ F T
  (Base6.exch_of carry pullF pullB meet nest eTBF T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest B B B F T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T B
  (tri B B F) T))) (Base6.trans meet nest pullF (carry _ _ F T (Base6.exch_of carry pullF pullB meet nest eTBF F))
  (carry _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B F F))))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F B (tri B B F) F T)) (Base6.c1_of carry
  pullF pullB meet nest _ _ F T (Base6.exch_of carry pullF pullB meet nest eFBT F))) (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  B B B T F))) (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (nest B B B T F)))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri B B B) T F F T)
  (Base6.trans meet nest pullF (carry _ _ (tri B B B) T h) (Base6.symm meet nest pullF (nest (tri B B B) F B T T))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T (nest B B
  B F B)) (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest B B B F B)))
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) B))) (nest
  T B (tri B B B) T T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T B (tri B B B) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T B (nest B
  B B T T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.n23 carry pullF
  pullB meet nest B B B T T)) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT)) T)))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B B T))) (Base6.c3_of carry pullF pullB meet
  nest _ _ T B (Base6.symm meet nest pullF (nest F B B B T)))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest T B (tri F B B) B T)) (Base6.symm meet nest pullF (nest T B (tri F B B)
  B T)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B F B
  B)) (Base6.symm meet nest pullF (nest T B F B B)))))) (Base6.symm meet nest pullF (pullF F F (tri (tri F B F) F F)
  (tri F F (tri T B F)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T B F))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F F F (tri F T B) F))) (Base6.trans meet nest pullF (carry _ _ F F
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eBFT)) B))) (Base6.n23 carry pullF pullB meet nest F B F (tri F F B) F))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.n23 carry pullF pullB meet nest
  F F F B F)) (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) F)))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B T F (tri F F F))) (Base6.symm meet nest pullF
  (nest F B T F (tri F F F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.c1_of carry pullF pullB meet nest _ _ F (tri F F F) (Base6.symm meet nest pullF h)) (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest (tri T F F) F F F F))) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (nest (tri T F F) F F F F)) (Base6.c1_of carry pullF pullB meet nest _ _ F F (nest T F F F F))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F F
  (Base6.n23 carry pullF pullB meet nest T F F F F)) (Base6.c1_of carry pullF pullB meet nest _ _ F F (Base6.exch_of
  carry pullF pullB meet nest eTFB F))) (Base6.trans meet nest pullF (nest F F (tri F B F) F F) (Base6.n23 carry pullF
  pullB meet nest F F (tri F B F) F F)))))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TFB ~ BTT` ties `T` and `F`: `col3_TFF_FBT` at the letters renamed -/
theorem col3_TFB_BTT (h : K (tri T F B) (tri B T T)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_TFF_FBT (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest (Base6.symm
    meet nest pullF h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TBF ~ FTT` ties `T` and `F`: `col3_TFF_FBT` at the letters renamed -/
theorem col3_TBF_FTT (h : K (tri T B F) (tri F T T)) : K T F :=
  (Base6.symm meet nest pullF (col3_TFF_FBT (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
    meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TBB ~ BFT` ties `T` and `F`: `col3_TFF_FBT` at the letters renamed -/
theorem col3_TBB_BFT (h : K (tri T B B) (tri B F T)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_TFF_FBT (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB
    eBFT meet nest h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FTB ~ BFF` ties `T` and `F`: `col3_TFF_FBT` at the letters renamed -/
theorem col3_FTB_BFF (h : K (tri F T B) (tri B F F)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (col3_TFF_FBT (F := F) (B :=
    T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FBB ~ BTF` ties `T` and `F`: `col3_TFF_FBT` at the letters renamed -/
theorem col3_FBB_BTF (h : K (tri F B B) (tri B T F)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TFF_FBT (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eFBT meet nest in
/-- `TFF ~ FBB` ties `T` and `F` -/
theorem col3_TFF_FBB (h : K (tri T F F) (tri F B B)) : K T F :=
  (Base6.symm meet nest pullF (pullB F F F T (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF B B (tri F
  F F) (tri T F F) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest B B T F F)) (Base6.trans meet nest pullF (carry _ _ B F (Base6.symm meet nest pullF
  (pullB F T (tri B F F) (tri B T F) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (nest B T F F T) (Base6.trans meet nest pullF (carry _ _ B T h) (Base6.symm meet
  nest pullF (pullF F B (tri B (tri B T T) T) (tri B (tri F B B) T) (Base6.symm meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest F B B (tri F B B) T)) (Base6.symm meet nest pullF (nest F B B (tri F B
  B) T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ (tri F B B) T (Base6.symm meet
  nest pullF h)) (Base6.symm meet nest pullF (nest (tri T F F) F B B T)))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (nest T F F F B)) (Base6.c1_of carry pullF pullB
  meet nest _ _ B T (Base6.n23 carry pullF pullB meet nest T F F F B))) (Base6.trans meet nest pullF (Base6.c1_of
  carry pullF pullB meet nest _ _ B T (Base6.exch_of carry pullF pullB meet nest eTFB B)) (nest F F (tri F B B) B
  T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F F (tri F B B) B T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (nest F B B B T)))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.n23 carry pullF pullB meet nest
  F B B B T)) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.exch_of carry pullF pullB meet nest eFBT T))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B T T))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F F B (tri B B T) T))) (Base6.trans meet nest pullF (carry _ _ F T
  (Base6.exch_of carry pullF pullB meet nest eFBT T)) (Base6.n23 carry pullF pullB meet nest F B B (tri B T T)
  T)))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (pullB F T (tri B (tri B T T) T) (tri B T (tri
  T T F)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest B (tri B T T) T F T) (Base6.trans meet nest
  pullF (carry _ _ B T (nest B T T T F)) (carry _ _ B T (Base6.n23 carry pullF pullB meet nest B T T T F))))
  (Base6.trans meet nest pullF (carry _ _ B T (Base6.exch_of carry pullF pullB meet nest eBTF F)) (Base6.trans meet
  nest pullF (carry _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F F)))
  (Base6.symm meet nest pullF (nest B T (tri T T F) F T)))))) (Base6.exch_of carry pullF pullB meet nest eBTF F))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T h) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T F B B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T T F B B)) (Base6.c1_of carry pullF pullB meet nest
  _ _ B B (Base6.symm meet nest pullF (pullB F F (tri F F T) (tri T T F) (Base6.symm meet nest pullF (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (pullB B T (tri F F (tri T F F)) (tri (tri T T F) F F) (Base6.symm meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry
  pullF pullB meet nest _ _ B T (nest T T F F F)) (nest T (tri T F F) F B T)) (Base6.trans meet nest pullF (carry _ _
  T T (nest T F F F B)) (carry _ _ T T (Base6.n23 carry pullF pullB meet nest T F F F B)))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (carry _ _ T T (Base6.exch_of carry pullF pullB meet nest eTFB B)) (carry _ _ T T
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B B)))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest T F (tri F F B) B T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
  meet nest _ _ B T (Base6.exch_of carry pullF pullB meet nest eTFB B)) (Base6.c1_of carry pullF pullB meet nest _ _ B
  T (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF h)))))))))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T F F)) (Base6.symm meet nest pullF
  (nest F F T F F))))))))) (Base6.trans meet nest pullF (nest F F T B B) (Base6.n23 carry pullF pullB meet nest F F T
  B B))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F
  (Base6.symm meet nest pullF (pullB T T (tri B F F) (tri T B B) (Base6.symm meet nest pullF (Base6.symm meet nest
  pullF (pullF T T (tri (tri B F F) T T) (tri (tri T B B) T T) (Base6.symm meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T B
  B) T T)) (carry _ _ T T (Base6.symm meet nest pullF (pullF T T (tri (tri T B F) F T) (tri T (tri T B B) T)
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri T B B)
  T)) (carry _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eFTB)) B)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T
  F T (tri T T B) T) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.n23 carry pullF pullB meet nest T T T B
  T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eFTB)) T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F T (tri T T T))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T F F T (tri T T T))) (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ T (tri T T T) h) (nest F B B T (tri T T T)))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B T (tri
  T T T)) (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.exch_of carry pullF pullB meet nest eBTF T)))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest T T T F T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest F B T (tri T T F) T)) (carry _ _ F T (Base6.exch_of carry pullF pullB meet nest eBTF F)))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ F T (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest T T T F F))) (Base6.symm meet nest pullF (nest F T (tri T T F) F T))) (Base6.trans meet
  nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.exch_of carry pullF pullB meet nest eFTB F))
  (Base6.trans meet nest pullF (nest T T (tri T B F) F T) (Base6.n23 carry pullF pullB meet nest T T (tri T B F) F
  T))))))))))) (Base6.trans meet nest pullF (carry _ _ T T (nest T B F F T)) (Base6.n23 carry pullF pullB meet nest T
  T (tri B F F) T T)))))))))) (Base6.symm meet nest pullF (pullB T T (tri B F (tri F F T)) (tri F F (tri B F F))
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullF F F (tri B (tri F F (tri
  F T T)) T) (tri (tri F F (tri B F F)) T T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _
  _ F F (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest F F B F F)))) (Base6.c3_of carry pullF pullB meet nest _ _ F F (nest F (tri F B F) F T T))) (Base6.trans meet
  nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.n23 carry pullF pullB meet nest F (tri F B F) F T
  T)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F B F) (tri F T T)))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ F (tri F T T) (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) F)))
  (carry _ _ F (tri F T T) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F F F))))
  (Base6.trans meet nest pullF (carry _ _ F (tri F T T) (Base6.symm meet nest pullF (nest T F F F F))) (carry _ _ F
  (tri F T T) (Base6.c1_of carry pullF pullB meet nest _ _ F F h))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (carry _ _ F (tri F T T) (nest F B B F F)) (carry _ _ F (tri F T T)
  (Base6.n23 carry pullF pullB meet nest F B B F F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F
  F B (tri B F F) (tri F T T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F F B) (tri B
  F F) F T T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ (tri F F B) T (nest B F F F T))
  (carry _ _ (tri F F B) T (Base6.n23 carry pullF pullB meet nest B F F F T))) (Base6.trans meet nest pullF (carry _ _
  (tri F F B) T (Base6.exch_of carry pullF pullB meet nest eBFT T)) (Base6.trans meet nest pullF (nest F F B (tri F F
  (tri F T T)) T) (Base6.n23 carry pullF pullB meet nest F F B (tri F F (tri F T T)) T))))))))) (Base6.trans meet nest
  pullF (carry _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T T))) (Base6.symm
  meet nest pullF (nest B F (tri F F T) T T)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B F F F T)) (Base6.symm meet nest pullF (nest B F F F T)))))))))) (Base6.n23
  carry pullF pullB meet nest B B F F F)))))))))

include carry pullF pullB eBTF eFTB eTFB eTBF eFBT meet nest in
/-- `TFF ~ BTT` ties `T` and `F`: `col3_TFF_FBB` at the letters renamed -/
theorem col3_TFF_BTT (h : K (tri T F F) (tri B T T)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_TFF_FBB (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eTFB meet nest (Base6.symm meet
    nest pullF h))))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `TBB ~ FTT` ties `T` and `F`: `col3_TFF_FBB` at the letters renamed -/
theorem col3_TBB_FTT (h : K (tri T B B) (tri F T T)) : K T F :=
  (Base6.symm meet nest pullF (col3_TFF_FBB (F := T) (B := B) (T := F) carry pullF pullB eBFT
    (RG.Any3.of_BTF_FTB_TBF_TFB carry pullF pullB meet nest eBTF eFTB eTBF) eFTB eBTF eTBF meet nest (Base6.symm meet
    nest pullF h)))

include carry pullF pullB eBTF eFTB eBFT eTBF meet nest in
/-- `TBB ~ BFF` ties `T` and `F`: `col3_TFF_FBB` at the letters renamed, and the exchange at `T` ties `F` -/
theorem col3_TBB_BFF (h : K (tri T B B) (tri B F F)) : K T F :=
  (Base6.symm meet nest pullF (collapse_third_back (F := F) (B := B) (T := T) carry pullF pullB eBTF meet nest
    (Base6.symm meet nest pullF (col3_TFF_FBB (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF
    (RG.Any3.of_BFT_BTF_FTB_FBT carry pullF pullB meet nest eBFT eBTF eFTB) eBFT meet nest h))))

include carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FTT ~ BFF` ties `T` and `F`: `col3_TFF_FBB` at the letters renamed -/
theorem col3_FTT_BFF (h : K (tri F T T) (tri B F F)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (col3_TFF_FBB (F := F) (B :=
    T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eFTB meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eTFB eTBF eFBT meet nest in
/-- `FBB ~ BTT` ties `T` and `F`: `col3_TFF_FBB` at the letters renamed, and the exchange at `F` ties `T` -/
theorem col3_FBB_BTT (h : K (tri F B B) (tri B T T)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TFF_FBB (F := B) (B := T) (T := F) carry pullF pullB eTFB (RG.Any3.of_FBT_TBF_TFB_BFT carry pullF pullB meet
    nest eFBT eTBF eTFB) eFBT eTBF eBTF meet nest h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TBB ~ FBT` ties `T` and `F` -/
theorem col3_TBB_FBT (h : K (tri T B B) (tri F B T)) : K T F :=
  (Base6.symm meet nest pullF (pullB B B F T (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullB T F (tri F
  B B) (tri T B B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T F h) (pullF F F (tri (tri F B T) T F) (tri F (tri F T
  B) F) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F B T) T F)) (Base6.symm meet nest
  pullF (nest F F (tri F B T) T F))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T F
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eTFB)) T))) (nest T F (tri F F T) T F))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry
  _ _ T F (Base6.n23 carry pullF pullB meet nest F F F T T)) (carry _ _ T F (Base6.symm meet nest pullF (Base6.exch_of
  carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) T)))) (Base6.trans meet
  nest pullF (Base6.n23 carry pullF pullB meet nest T B F (tri F F T) F) (Base6.trans meet nest pullF (Base6.c3_of
  carry pullF pullB meet nest _ _ T B (Base6.n23 carry pullF pullB meet nest F F F T F)) (Base6.c3_of carry pullF
  pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eBFT)) F))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B B F (tri F F
  F))) (Base6.symm meet nest pullF (nest T B B F (tri F F F)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ F (tri F F F) h) (Base6.trans meet nest pullF (nest F B T F (tri F F F)) (Base6.n23 carry pullF
  pullB meet nest F B T F (tri F F F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ F B (Base6.exch_of carry pullF pullB meet nest eTFB F)) (Base6.c3_of carry pullF pullB
  meet nest _ _ F B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B F)))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B F (tri F F B) F)) (Base6.trans
  meet nest pullF (carry _ _ F F (Base6.exch_of carry pullF pullB meet nest eBFT B)) (Base6.n23 carry pullF pullB meet
  nest F F F (tri F T B) F)))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T B F)
  (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (pullB B B (tri F B B) (tri T B F)
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB B T (tri F B (tri B B
  B)) (tri (tri T B F) B B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (nest T B
  F B B)) (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.n23 carry pullF pullB meet nest T B F B B)))
  (Base6.trans meet nest pullF (nest T B (tri F B B) B T) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB
  meet nest T B (tri F B B) B T) (Base6.c3_of carry pullF pullB meet nest _ _ T B (nest F B B B T))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.n23 carry pullF
  pullB meet nest F B B B T)) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.exch_of carry pullF pullB meet
  nest eFBT T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest B B B T T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ T B (Base6.symm meet nest pullF (nest B B B T T))) (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest T B (tri B B B) T T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T B (tri B B B) T T)) (Base6.c1_of carry pullF pullB
  meet nest _ _ T T (Base6.exch_of carry pullF pullB meet nest eTBF B))) (Base6.trans meet nest pullF (Base6.c1_of
  carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B F B)))
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (nest B B
  B F B))) (nest (tri B B B) F B T T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ (tri B B
  B) T (Base6.symm meet nest pullF h)) (Base6.symm meet nest pullF (nest (tri B B B) T B B T))) (Base6.trans meet nest
  pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (nest B B B T B)) (Base6.trans meet nest pullF (Base6.c1_of
  carry pullF pullB meet nest _ _ B T (Base6.n23 carry pullF pullB meet nest B B B T B)) (Base6.c1_of carry pullF
  pullB meet nest _ _ B T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eFBT)) B))))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F B B B B)) (Base6.symm meet nest pullF (nest F B B B B))))))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) B)) (pullB T T (tri T F (tri F F B))
  (tri T T (tri F F F)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T F (tri F F B) T T) (carry _
  _ T T (Base6.n23 carry pullF pullB meet nest F F F B T))) (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm
  meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF
  eTFB)) T))) (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest T F F F T))) (Base6.symm meet nest pullF (nest T T (tri F F F) T T))))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (pullF T T (tri (tri T B F) T F) (tri T T (tri F F F)) (Base6.symm meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  T T F F F))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri T F F) F))) (Base6.trans
  meet nest pullF (carry _ _ T F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm
  meet nest pullF (Base6.symm meet nest pullF eBTF)) F))) (Base6.n23 carry pullF pullB meet nest T B T (tri T T F)
  F))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B
  (Base6.n23 carry pullF pullB meet nest T T T F F)) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet
  nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF))
  F)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B B T (tri T
  T F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T B B T (tri T T F))) (Base6.c1_of carry pullF
  pullB meet nest _ _ T (tri T T F) h))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (nest F B T T (tri T T F)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri B T
  T) T T F))) (Base6.trans meet nest pullF (carry _ _ F F (nest B T T T T)) (Base6.trans meet nest pullF (carry _ _ F
  F (Base6.n23 carry pullF pullB meet nest B T T T T)) (carry _ _ F F (Base6.exch_of carry pullF pullB meet nest eBTF
  T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ F F (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T T F T))) (Base6.symm meet nest pullF (nest F T (tri T T F) T F)))
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T F (Base6.exch_of carry pullF pullB meet
  nest eFTB F)) (Base6.trans meet nest pullF (nest T T (tri T B F) T F) (Base6.n23 carry pullF pullB meet nest T T
  (tri T B F) T F))))))))) (Base6.c1_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF (pullB B B
  (tri F B B) (tri T B F) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB
  B T (tri F B (tri B B B)) (tri (tri T B F) B B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ B T (nest T B F B B)) (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.n23 carry pullF
  pullB meet nest T B F B B))) (Base6.trans meet nest pullF (nest T B (tri F B B) B T) (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T B (tri F B B) B T) (Base6.c3_of carry pullF pullB meet nest _ _ T B (nest F
  B B B T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _
  T B (Base6.n23 carry pullF pullB meet nest F B B B T)) (Base6.c3_of carry pullF pullB meet nest _ _ T B
  (Base6.exch_of carry pullF pullB meet nest eFBT T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
  meet nest _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B T T))) (Base6.trans meet
  nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (nest B B B T T)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B (tri B B B) T T)))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T B (tri B B B) T
  T)) (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.exch_of carry pullF pullB meet nest eTBF B)))
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest B B B F B))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T
  T (Base6.symm meet nest pullF (nest B B B F B))) (nest (tri B B B) F B T T)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ (tri B B B) T (Base6.symm meet nest pullF h)) (Base6.symm meet nest pullF
  (nest (tri B B B) T B B T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (nest B B
  B T B)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.n23 carry pullF pullB
  meet nest B B B T B)) (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF (Base6.exch_of
  carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT)) B))))))))))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B B B)) (Base6.symm meet nest
  pullF (nest F B B B B)))))))))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TFF ~ BFT` ties `T` and `F`: `col3_TBB_FBT` at the letters renamed -/
theorem col3_TFF_BFT (h : K (tri T F F) (tri B F T)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_TBB_FBT (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB
    eBFT meet nest h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TFB ~ BFF` ties `T` and `F`: `col3_TBB_FBT` at the letters renamed -/
theorem col3_TFB_BFF (h : K (tri T F B) (tri B F F)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_TBB_FBT (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest (Base6.symm
    meet nest pullF h))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TBF ~ FBB` ties `T` and `F`: `col3_TBB_FBT` at the letters renamed -/
theorem col3_TBF_FBB (h : K (tri T B F) (tri F B B)) : K T F :=
  (Base6.symm meet nest pullF (col3_TBB_FBT (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
    meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FTT ~ BTF` ties `T` and `F`: `col3_TBB_FBT` at the letters renamed -/
theorem col3_FTT_BTF (h : K (tri F T T) (tri B T F)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TBB_FBT (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest h)))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FTB ~ BTT` ties `T` and `F`: `col3_TBB_FBT` at the letters renamed -/
theorem col3_FTB_BTT (h : K (tri F T B) (tri B T T)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (col3_TBB_FBT (F := F) (B :=
    T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `FTB ~ FBT` ties `T` and `F` -/
theorem col3_FTB_FBT (h : K (tri F T B) (tri F B T)) : K T F :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB B B B T (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF (pullB F T (tri B B B) (tri T B B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T B B F T) (Base6.n23 carry pullF
  pullB meet nest T B B F T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (pullF B B
  (tri B F T) (tri F B T) (Base6.trans meet nest pullF (pullF F B (tri B B (tri B F T)) (tri B (tri B F B) T)
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eTBF)) T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B
  T B (tri B B T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F B T B (tri B B T))) (Base6.trans
  meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B (tri B B T) (Base6.symm meet nest pullF h)) (nest F T
  B B (tri B B T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F (tri T B B) B B T)) (carry _ _ F T (nest T B B B B))) (Base6.trans meet nest pullF
  (carry _ _ F T (Base6.n23 carry pullF pullB meet nest T B B B B)) (Base6.trans meet nest pullF (carry _ _ F T
  (Base6.exch_of carry pullF pullB meet nest eTBF B)) (Base6.n23 carry pullF pullB meet nest F B B (tri B F B) T))))))
  (Base6.n23 carry pullF pullB meet nest B B F B T)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
  meet nest _ _ T B (Base6.symm meet nest pullF h)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  T B F T B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T B (pullF B B (tri B F T) (tri
  F B T) (Base6.trans meet nest pullF (pullF F B (tri B B (tri B F T)) (tri B (tri B F B) T) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eTBF)) T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B T B (tri B B T))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F B T B (tri B B T))) (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ B (tri B B T) (Base6.symm meet nest pullF h)) (nest F T B B (tri B B
  T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F (tri T B B) B B T)) (carry _ _ F T (nest T B B B B))) (Base6.trans meet nest pullF (carry _ _ F T
  (Base6.n23 carry pullF pullB meet nest T B B B B)) (Base6.trans meet nest pullF (carry _ _ F T (Base6.exch_of carry
  pullF pullB meet nest eTBF B)) (Base6.n23 carry pullF pullB meet nest F B B (tri B F B) T)))))) (Base6.n23 carry
  pullF pullB meet nest B B F B T)))) (carry _ _ T B (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T F T B B) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
  nest _ _ T F (Base6.symm meet nest pullF (pullB T T (tri B B F) (tri T B B) (Base6.symm meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (pullF F B (tri B (tri B F T) T) (tri (tri T B B) T T) (Base6.symm meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F
  B (nest T B B T T)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  F B T (tri B B T) T)) (Base6.symm meet nest pullF (nest F B T (tri B B T) T)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ (tri B B T) T (Base6.symm meet nest pullF
  h)) (nest F T B (tri B B T) T)) (Base6.trans meet nest pullF (carry _ _ F T (Base6.exch_of carry pullF pullB meet
  nest eTBF T)) (Base6.n23 carry pullF pullB meet nest F B B (tri B F T) T))))))) (Base6.symm meet nest pullF (nest B
  B F T T))))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F B B F)))))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T F (Base6.symm meet nest pullF
  (pullF B B (tri B F B) (tri F B B) (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF F B (tri B B (tri
  B F B)) (tri B B (tri F B B)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest B B F B B))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B
  (tri B F B) B))) (Base6.trans meet nest pullF (carry _ _ F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) B))) (Base6.symm meet nest pullF
  (nest F T B (tri B B B) B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ (tri B B B) B h) (nest F B T (tri B B B) B)) (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F B T (tri B B B) B) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B
  (Base6.n23 carry pullF pullB meet nest T B B B B)) (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.exch_of
  carry pullF pullB meet nest eTBF B))))))))))))) (Base6.n23 carry pullF pullB meet nest T B F B F)) (Base6.trans meet
  nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (pullF B B (tri B F F) (tri
  F B F) (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF F B (tri B B (tri B F F)) (tri B B (tri F B
  F)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest B B F B F))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B (tri B F B) F)))
  (Base6.trans meet nest pullF (carry _ _ F F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) B))) (Base6.symm meet nest pullF (nest F T B (tri B B
  B) F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ (tri
  B B B) F h) (nest F B T (tri B B B) F)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F B T
  (tri B B B) F) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.n23 carry pullF
  pullB meet nest T B B B F)) (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.exch_of carry pullF pullB meet
  nest eTBF F))))))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullF F B (tri B (tri B F F) F)
  (tri T B (tri B F F)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B T B (tri B F
  F))) (Base6.symm meet nest pullF (nest F B T B (tri B F F)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ B (tri B F F) (Base6.symm meet nest pullF h)) (nest F T B B (tri B F F)))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri T
  B B) B F F)) (carry _ _ F F (nest T B B B F))) (Base6.trans meet nest pullF (carry _ _ F F (Base6.n23 carry pullF
  pullB meet nest T B B B F)) (Base6.trans meet nest pullF (carry _ _ F F (Base6.exch_of carry pullF pullB meet nest
  eTBF F)) (Base6.n23 carry pullF pullB meet nest F B B (tri B F F) F)))))))) (pullB B T (tri B (tri B F F) F) (tri B
  F (tri F F T)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest B (tri B F F) F B T) (Base6.trans
  meet nest pullF (carry _ _ B T (nest B F F F B)) (carry _ _ B T (Base6.n23 carry pullF pullB meet nest B F F F B))))
  (Base6.trans meet nest pullF (carry _ _ B T (Base6.exch_of carry pullF pullB meet nest eBFT B)) (Base6.trans meet
  nest pullF (carry _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T B)))
  (Base6.symm meet nest pullF (nest B F (tri F F T) B T))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (pullF T B (tri (tri B B F) F B) (tri B F (tri F F T)) (Base6.symm meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.exch_of carry pullF pullB meet nest eBFT T)) (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F F F T T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B F (tri F F T)
  T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T T (Base6.exch_of carry pullF pullB meet
  nest eBFT T)) (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T T))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T F (tri F F T) T T)) (Base6.c1_of carry pullF pullB
  meet nest _ _ T T (Base6.exch_of carry pullF pullB meet nest eTFB T))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ F F
  (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eBFT)) B))) (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest B F F F B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry
  pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (nest B F F F B))) (nest (tri B F F) F B T T))
  (Base6.trans meet nest pullF (carry _ _ (tri B F F) T (Base6.symm meet nest pullF h)) (nest B F F (tri F T B) T)))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ B T (Base6.symm
  meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF
  eBFT)) B))) (Base6.trans meet nest pullF (carry _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest B F F F B))) (carry _ _ B T (Base6.symm meet nest pullF (nest B F F F B))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri B F F) F B T) (Base6.c3_of carry pullF
  pullB meet nest _ _ B (tri B F F) (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF (Base6.n23 carry
  pullF pullB meet nest B B F F (tri F T B)) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest
  pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT))
  B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F F B))) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (nest B F F F B))) (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest B B (tri B F F) F B)))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (nest B B (tri B F F) F B)) (Base6.c1_of carry pullF pullB meet nest _ _
  F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm
  meet nest pullF eTBF)) F)))) (Base6.trans meet nest pullF (nest T B (tri B B F) F B) (Base6.n23 carry pullF pullB
  meet nest T B (tri B B F) F B))))))))) (pullF F B (tri (tri B B F) F B) (tri T (tri B B F) B) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B (tri B B
  F) F B)) (Base6.trans meet nest pullF (carry _ _ F B (Base6.n23 carry pullF pullB meet nest B B B F F)) (carry _ _ F
  B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm
  meet nest pullF eTBF)) F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest F T B (tri B B F) B)) (Base6.c1_of carry pullF pullB meet nest _ _ (tri B B F) B h)) (Base6.trans meet nest
  pullF (nest F B T (tri B B F) B) (Base6.n23 carry pullF pullB meet nest F B T (tri B B F) B)))))) (Base6.trans meet
  nest pullF (Base6.n23 carry pullF pullB meet nest T B B F B) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ T B (pullF B B (tri B F B) (tri F B B) (Base6.trans meet nest pullF (pullF F B (tri B B (tri B F
  B)) (tri B (tri B F B) B) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) B))) (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F B T B (tri B B B)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F
  B T B (tri B B B))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B (tri B B B)
  (Base6.symm meet nest pullF h)) (nest F T B B (tri B B B))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri T B B) B B B)) (carry _ _ F B (nest
  T B B B B))) (Base6.trans meet nest pullF (carry _ _ F B (Base6.n23 carry pullF pullB meet nest T B B B B))
  (Base6.trans meet nest pullF (carry _ _ F B (Base6.exch_of carry pullF pullB meet nest eTBF B)) (Base6.n23 carry
  pullF pullB meet nest F B B (tri B F B) B)))))) (Base6.n23 carry pullF pullB meet nest B B F B B)))) (Base6.symm
  meet nest pullF (pullB B T (tri (tri B B B) F T) (tri T B (tri F B B)) (Base6.symm meet nest pullF (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T B (tri F B B) B T) (Base6.trans meet
  nest pullF (Base6.n23 carry pullF pullB meet nest T B (tri F B B) B T) (Base6.c3_of carry pullF pullB meet nest _ _
  T B (nest F B B B T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
  meet nest _ _ T B (Base6.n23 carry pullF pullB meet nest F B B B T)) (Base6.c3_of carry pullF pullB meet nest _ _ T
  B (Base6.exch_of carry pullF pullB meet nest eFBT T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
  meet nest _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B T T))) (Base6.c3_of carry
  pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (nest B B B T T)))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest T B (tri B B B) T T)) (Base6.symm meet nest pullF (nest T B (tri B B B) T T))) (Base6.trans meet nest
  pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.exch_of carry pullF pullB meet nest eTBF B))
  (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  B B B F B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _
  _ T T (Base6.symm meet nest pullF (nest B B B F B))) (nest (tri B B B) F B T T)) (Base6.trans meet nest pullF (carry
  _ _ (tri B B B) T (Base6.symm meet nest pullF h)) (Base6.symm meet nest pullF (nest (tri B B B) F T B
  T)))))))))))))))))))) (pullB B B B F (pullB F T (tri B B B) (tri F B B) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (pullB B T (tri (tri B B B) F T) (tri T B
  (tri F B B)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri B B
  B) F T B T) (Base6.trans meet nest pullF (carry _ _ (tri B B B) T h) (Base6.symm meet nest pullF (nest (tri B B B) F
  B T T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T
  (nest B B B F B)) (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest B B B F
  B))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) B))) (nest
  T B (tri B B B) T T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T B (tri B B B) T T) (Base6.c3_of carry pullF pullB meet nest _ _ T B (nest B
  B B T T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.n23 carry pullF
  pullB meet nest B B B T T)) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT)) T)))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B B T))) (Base6.c3_of carry pullF pullB meet
  nest _ _ T B (Base6.symm meet nest pullF (nest F B B B T)))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest T B (tri F B B) B T)) (Base6.symm meet nest pullF (nest T B (tri F B B)
  B T))))))) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (pullF B B (tri B F B) (tri
  F B B) (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF F B (tri B B (tri B F B)) (tri B B (tri F B
  B)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest B B F B B))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B (tri B F B) B)))
  (Base6.trans meet nest pullF (carry _ _ F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) B))) (Base6.symm meet nest pullF (nest F T B (tri B B
  B) B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ (tri
  B B B) B h) (nest F B T (tri B B B) B)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F B T
  (tri B B B) B) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.n23 carry pullF
  pullB meet nest T B B B B)) (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.exch_of carry pullF pullB meet
  nest eTBF B)))))))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullF F B (tri B (tri B F F) B)
  (tri T B (tri B F B)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B T B (tri B F
  B))) (Base6.symm meet nest pullF (nest F B T B (tri B F B)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ B (tri B F B) (Base6.symm meet nest pullF h)) (nest F T B B (tri B F B)))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri T
  B B) B F B)) (carry _ _ F B (nest T B B B F))) (Base6.trans meet nest pullF (carry _ _ F B (Base6.n23 carry pullF
  pullB meet nest T B B B F)) (Base6.trans meet nest pullF (carry _ _ F B (Base6.exch_of carry pullF pullB meet nest
  eTBF F)) (Base6.n23 carry pullF pullB meet nest F B B (tri B F F) B)))))))) (Base6.trans meet nest pullF (pullF T B
  (tri B (tri B F F) B) (tri B F (tri F F T)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest
  pullF (nest B B F F B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest T B (tri B B F) F B)) (Base6.symm meet nest pullF (nest T B (tri B B F) F B)))) (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ F B (Base6.exch_of carry pullF pullB meet nest eTBF F)) (Base6.trans
  meet nest pullF (nest B B (tri B F F) F B) (Base6.n23 carry pullF pullB meet nest B B (tri B F F) F B))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (nest B F
  F F B)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.n23 carry pullF pullB
  meet nest B F F F B)) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.exch_of carry pullF pullB meet nest
  eBFT B)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF
  pullB meet nest _ _ F F h)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B T))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B F (tri F F B) T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (carry _ _ B T (Base6.exch_of carry pullF pullB meet nest eBFT B)) (Base6.trans
  meet nest pullF (carry _ _ B T (Base6.c3_of carry pullF pullB meet nest _ _ F F h)) (carry _ _ B T (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F F F B T))))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (nest B F (tri F F B) T T)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T
  (Base6.exch_of carry pullF pullB meet nest eBFT B)) (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.c3_of
  carry pullF pullB meet nest _ _ F F h))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of
  carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) T))) (Base6.trans meet nest pullF (nest T F (tri F F
  T) T T) (carry _ _ T T (Base6.n23 carry pullF pullB meet nest F F F T T)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) T))) (Base6.n23 carry pullF pullB meet nest T B F
  (tri F F T) T)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.n23 carry pullF
  pullB meet nest F F F T T)) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) T)))))))))
  (Base6.symm meet nest pullF (pullB B T (tri B B (tri F F F)) (tri B F (tri F F T)) (Base6.symm meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest B F (tri F F T) B T) (carry _ _ B T (Base6.n23 carry
  pullF pullB meet nest F F F T B))) (Base6.trans meet nest pullF (carry _ _ B T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) B)))
  (Base6.trans meet nest pullF (carry _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F
  F B))) (Base6.symm meet nest pullF (nest B B (tri F F F) B T))))))))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (pullF F B (tri B B (tri F F F)) (tri T (tri B B F) F) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest B B F F F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F B B (tri B F F) F)) (carry _ _ F F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) F))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (nest F T B (tri B B F) F)) (Base6.c1_of carry pullF pullB meet nest _ _
  (tri B B F) F h)) (Base6.trans meet nest pullF (nest F B T (tri B B F) F) (Base6.n23 carry pullF pullB meet nest F B
  T (tri B B F) F))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T B B F F) (Base6.c3_of
  carry pullF pullB meet nest _ _ T B (pullF B B (tri B F F) (tri F B F) (Base6.trans meet nest pullF (pullF F B (tri
  B B (tri B F F)) (tri B (tri B F B) F) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) F))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F B T B (tri B B F)))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (nest F B T B (tri B B F))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B (tri B
  B F) (Base6.symm meet nest pullF h)) (nest F T B B (tri B B F))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri T B B) B B F)) (carry _ _ F F
  (nest T B B B B))) (Base6.trans meet nest pullF (carry _ _ F F (Base6.n23 carry pullF pullB meet nest T B B B B))
  (Base6.trans meet nest pullF (carry _ _ F F (Base6.exch_of carry pullF pullB meet nest eTBF B)) (Base6.n23 carry
  pullF pullB meet nest F B B (tri B F B) F)))))) (Base6.n23 carry pullF pullB meet nest B B F B F)))))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B F B F)) (Base6.trans meet
  nest pullF (carry _ _ T F (pullF B B (tri B F B) (tri F B B) (Base6.trans meet nest pullF (pullF F B (tri B B (tri B
  F B)) (tri B (tri B F B) B) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) B))) (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F B T B (tri B B B)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F
  B T B (tri B B B))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B (tri B B B)
  (Base6.symm meet nest pullF h)) (nest F T B B (tri B B B))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri T B B) B B B)) (carry _ _ F B (nest
  T B B B B))) (Base6.trans meet nest pullF (carry _ _ F B (Base6.n23 carry pullF pullB meet nest T B B B B))
  (Base6.trans meet nest pullF (carry _ _ F B (Base6.exch_of carry pullF pullB meet nest eTBF B)) (Base6.n23 carry
  pullF pullB meet nest F B B (tri B F B) B)))))) (Base6.n23 carry pullF pullB meet nest B B F B B)))) (Base6.n23
  carry pullF pullB meet nest T F B B F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (pullB T T (tri B B F) (tri T B B) (Base6.trans
  meet nest pullF (pullF F B (tri (tri B B F) T T) (tri T (tri B B T) T) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B (tri B B F) T T))
  (Base6.trans meet nest pullF (carry _ _ F T (Base6.n23 carry pullF pullB meet nest B B B F T)) (carry _ _ F T
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eTBF)) T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest
  F T B (tri B B T) T)) (Base6.c1_of carry pullF pullB meet nest _ _ (tri B B T) T h)) (Base6.trans meet nest pullF
  (nest F B T (tri B B T) T) (Base6.n23 carry pullF pullB meet nest F B T (tri B B T) T))))) (Base6.symm meet nest
  pullF (nest T B B T T))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F T B B)))
  (Base6.trans meet nest pullF (carry _ _ T B h) (Base6.trans meet nest pullF (carry _ _ T B (Base6.symm meet nest
  pullF (pullF B B (tri B F T) (tri F B T) (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF F B (tri B B
  (tri B F T)) (tri B B (tri F B T)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B F B T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest F B B (tri B F B) T))) (Base6.trans meet nest pullF (carry _ _ F T (Base6.symm meet nest pullF (Base6.exch_of
  carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) B))) (Base6.symm meet
  nest pullF (nest F T B (tri B B B) T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of
  carry pullF pullB meet nest _ _ (tri B B B) T h) (nest F B T (tri B B B) T)) (Base6.trans meet nest pullF (Base6.n23
  carry pullF pullB meet nest F B T (tri B B B) T) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
  nest _ _ F B (Base6.n23 carry pullF pullB meet nest T B B B T)) (Base6.c3_of carry pullF pullB meet nest _ _ F B
  (Base6.exch_of carry pullF pullB meet nest eTBF T))))))))))))) (Base6.n23 carry pullF pullB meet nest T B F T B))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B h)
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (pullF B B
  (tri B F T) (tri F B T) (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF F B (tri B B (tri B F T))
  (tri B B (tri F B T)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest B B F B T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B
  (tri B F B) T))) (Base6.trans meet nest pullF (carry _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) B))) (Base6.symm meet nest pullF
  (nest F T B (tri B B B) T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ (tri B B B) T h) (nest F B T (tri B B B) T)) (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F B T (tri B B B) T) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B
  (Base6.n23 carry pullF pullB meet nest T B B B T)) (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.exch_of
  carry pullF pullB meet nest eTBF T))))))))))))) (Base6.symm meet nest pullF (pullF F B (tri B (tri B F F) T) (tri T
  B (tri B F T)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B T B (tri B F T))) (Base6.symm
  meet nest pullF (nest F B T B (tri B F T)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _
  _ B (tri B F T) (Base6.symm meet nest pullF h)) (nest F T B B (tri B F T)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri T B B) B F
  T)) (carry _ _ F T (nest T B B B F))) (Base6.trans meet nest pullF (carry _ _ F T (Base6.n23 carry pullF pullB meet
  nest T B B B F)) (Base6.trans meet nest pullF (carry _ _ F T (Base6.exch_of carry pullF pullB meet nest eTBF F))
  (Base6.n23 carry pullF pullB meet nest F B B (tri B F F) T)))))))))) (Base6.trans meet nest pullF (carry _ _ B T
  (pullF B B (tri B F F) (tri F B F) (Base6.trans meet nest pullF (pullF F B (tri B B (tri B F F)) (tri B (tri B F B)
  F) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eTBF)) F))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B
  T B (tri B B F)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F B T B (tri B B F))) (Base6.trans
  meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B (tri B B F) (Base6.symm meet nest pullF h)) (nest F T
  B B (tri B B F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F (tri T B B) B B F)) (carry _ _ F F (nest T B B B B))) (Base6.trans meet nest pullF
  (carry _ _ F F (Base6.n23 carry pullF pullB meet nest T B B B B)) (Base6.trans meet nest pullF (carry _ _ F F
  (Base6.exch_of carry pullF pullB meet nest eTBF B)) (Base6.n23 carry pullF pullB meet nest F B B (tri B F B) F))))))
  (Base6.n23 carry pullF pullB meet nest B B F B F)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest
  B F B F T)) (Base6.c1_of carry pullF pullB meet nest _ _ F T (pullF B B (tri B F B) (tri F B B) (Base6.trans meet
  nest pullF (pullF F B (tri B B (tri B F B)) (tri B (tri B F B) B) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) B)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B T B (tri B B B)))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest F B T B (tri B B B))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ B (tri B B B) (Base6.symm meet nest pullF h)) (nest F T B B (tri B B B))))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri T
  B B) B B B)) (carry _ _ F B (nest T B B B B))) (Base6.trans meet nest pullF (carry _ _ F B (Base6.n23 carry pullF
  pullB meet nest T B B B B)) (Base6.trans meet nest pullF (carry _ _ F B (Base6.exch_of carry pullF pullB meet nest
  eTBF B)) (Base6.n23 carry pullF pullB meet nest F B B (tri B F B) B)))))) (Base6.n23 carry pullF pullB meet nest B B
  F B B))))))))))))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `TFB ~ TBF` ties `T` and `F`: `col3_FTB_FBT` at the letters renamed -/
theorem col3_TFB_TBF (h : K (tri T F B) (tri T B F)) : K T F :=
  (Base6.symm meet nest pullF (col3_FTB_FBT (F := T) (B := B) (T := F) carry pullF pullB eFTB eBTF eFBT eTBF meet nest
    h))

include carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BTF ~ BFT` ties `T` and `F`: `col3_FTB_FBT` at the letters renamed -/
theorem col3_BTF_BFT (h : K (tri B T F) (tri B F T)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_FTB_FBT (F := B) (B := F) (T := T) carry pullF pullB eTBF eFBT eTFB eBFT meet
    nest h))))

include carry pullF pullB eBTF eTFB eBFT eFBT meet nest in
/-- `TFB ~ FTB` ties `T` and `F` -/
theorem col3_TFB_FTB (h : K (tri T F B) (tri F T B)) : K T F :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB B B B T (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF (pullB T T (tri B B B) (tri T B B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (nest T B B T T) (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest T B B T T) (Base6.c3_of carry pullF pullB meet nest _ _ T B (pullB T B (tri B T T) (tri T T F)
  (Base6.trans meet nest pullF (pullF F T (tri (tri B T T) T B) (tri T T (tri F T B)) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (nest B T T T B)) (Base6.c3_of carry
  pullF pullB meet nest _ _ F T (Base6.n23 carry pullF pullB meet nest B T T T B))) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.exch_of carry pullF pullB meet nest eBTF B)) (Base6.c3_of
  carry pullF pullB meet nest _ _ F T (Base6.c3_of carry pullF pullB meet nest _ _ T T h))))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F T B)) (Base6.symm meet nest pullF
  (nest T T F T B)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T B T T F)) (carry _ _ T F (pullB T B (tri B T T) (tri T T F) (Base6.trans
  meet nest pullF (pullF F T (tri (tri B T T) T B) (tri T T (tri F T B)) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (nest B T T T B)) (Base6.c3_of carry pullF pullB
  meet nest _ _ F T (Base6.n23 carry pullF pullB meet nest B T T T B))) (Base6.trans meet nest pullF (Base6.c3_of
  carry pullF pullB meet nest _ _ F T (Base6.exch_of carry pullF pullB meet nest eBTF B)) (Base6.c3_of carry pullF
  pullB meet nest _ _ F T (Base6.c3_of carry pullF pullB meet nest _ _ T T h))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F T B)) (Base6.symm meet nest pullF (nest T T
  F T B))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F F) (Base6.c3_of carry pullF
  pullB meet nest _ _ T T (Base6.symm meet nest pullF (pullB T T (tri F F B) (tri T F F) (Base6.symm meet nest pullF
  (Base6.symm meet nest pullF (pullF F F (tri (tri F F B) T T) (tri (tri T F F) T T) (Base6.symm meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri T F F) T
  T)) (Base6.trans meet nest pullF (carry _ _ F T (Base6.symm meet nest pullF (pullB F B (tri F (tri F F B) T) (tri F
  (tri T F F) T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (nest F (tri T F F) T F B) (Base6.n23 carry pullF pullB meet nest F
  (tri T F F) T F B)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F (tri T F F) h)
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F T F F (tri F T B)) (Base6.c3_of carry pullF
  pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eBFT)) B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T B F (tri F F B))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest F T B F (tri F F B))) (Base6.c1_of carry pullF pullB meet nest _ _ F (tri F
  F B) (Base6.symm meet nest pullF h)))) (Base6.trans meet nest pullF (nest T F B F (tri F F B)) (Base6.trans meet
  nest pullF (Base6.n23 carry pullF pullB meet nest T F B F (tri F F B)) (Base6.c3_of carry pullF pullB meet nest _ _
  T F (Base6.exch_of carry pullF pullB meet nest eBFT B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F F F T B))) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm
  meet nest pullF (nest F F F T B)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest T F (tri F F F) T B)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T F (tri F F F)
  T B)) (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.exch_of carry pullF pullB meet nest eTFB F)))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T B
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B F))) (Base6.trans meet nest pullF (nest F
  (tri F F B) F T B) (Base6.n23 carry pullF pullB meet nest F (tri F F B) F T B))) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ F (tri F F B) (Base6.symm meet nest pullF h)) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri F F B) T F B)) (Base6.symm meet nest
  pullF (nest F (tri F F B) T F B))))))))))) (Base6.n23 carry pullF pullB meet nest F F (tri F F B) T T)))))))))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest T T F F B)) (Base6.trans meet nest pullF (carry _ _ T B (Base6.symm meet nest pullF (pullB T T (tri F F B)
  (tri T F F) (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF F F (tri (tri F F B) T T) (tri (tri T F
  F) T T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F F (tri T F F) T T)) (Base6.trans meet nest pullF (carry _ _ F T (Base6.symm meet nest pullF (pullB
  F B (tri F (tri F F B) T) (tri F (tri T F F) T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F (tri T F F) T F B)
  (Base6.n23 carry pullF pullB meet nest F (tri T F F) T F B)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ F (tri T F F) h) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F T F F
  (tri F T B)) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) B)))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T B F (tri F F
  B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F T B F (tri F F B))) (Base6.c1_of carry pullF
  pullB meet nest _ _ F (tri F F B) (Base6.symm meet nest pullF h)))) (Base6.trans meet nest pullF (nest T F B F (tri
  F F B)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F B F (tri F F B)) (Base6.c3_of carry
  pullF pullB meet nest _ _ T F (Base6.exch_of carry pullF pullB meet nest eBFT B)))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T B))) (Base6.c3_of carry pullF pullB meet
  nest _ _ T F (Base6.symm meet nest pullF (nest F F F T B)))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest T F (tri F F F) T B)) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest T F (tri F F F) T B)) (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.exch_of carry pullF
  pullB meet nest eTFB F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
  meet nest _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B F))) (Base6.trans meet
  nest pullF (nest F (tri F F B) F T B) (Base6.n23 carry pullF pullB meet nest F (tri F F B) F T B))) (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F (tri F F B) (Base6.symm meet nest pullF h))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri F F B) T F
  B)) (Base6.symm meet nest pullF (nest F (tri F F B) T F B))))))))))) (Base6.n23 carry pullF pullB meet nest F F (tri
  F F B) T T)))))))))) (Base6.symm meet nest pullF (nest T F F B B)))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (pullB T T (tri F F B) (tri
  T F F) (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF F F (tri (tri F F B) T T) (tri (tri T F F) T
  T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F F (tri T F F) T T)) (Base6.trans meet nest pullF (carry _ _ F T (Base6.symm meet nest pullF (pullB F B
  (tri F (tri F F B) T) (tri F (tri T F F) T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F (tri T F F) T F B) (Base6.n23
  carry pullF pullB meet nest F (tri T F F) T F B)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
  nest _ _ F (tri T F F) h) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F T F F (tri F T B))
  (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) B)))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T B F (tri F F
  B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F T B F (tri F F B))) (Base6.c1_of carry pullF
  pullB meet nest _ _ F (tri F F B) (Base6.symm meet nest pullF h)))) (Base6.trans meet nest pullF (nest T F B F (tri
  F F B)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F B F (tri F F B)) (Base6.c3_of carry
  pullF pullB meet nest _ _ T F (Base6.exch_of carry pullF pullB meet nest eBFT B)))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T B))) (Base6.c3_of carry pullF pullB meet
  nest _ _ T F (Base6.symm meet nest pullF (nest F F F T B)))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest T F (tri F F F) T B)) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest T F (tri F F F) T B)) (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.exch_of carry pullF
  pullB meet nest eTFB F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB
  meet nest _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B F))) (Base6.trans meet
  nest pullF (nest F (tri F F B) F T B) (Base6.n23 carry pullF pullB meet nest F (tri F F B) F T B))) (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F (tri F F B) (Base6.symm meet nest pullF h))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri F F B) T F
  B)) (Base6.symm meet nest pullF (nest F (tri F F B) T F B))))))))))) (Base6.n23 carry pullF pullB meet nest F F (tri
  F F B) T T)))))))))) (Base6.symm meet nest pullF (pullB F T (tri B B (tri B T T)) (tri (tri F F B) B B) (Base6.symm
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of
  carry pullF pullB meet nest _ _ F T (nest F F B B B)) (nest F (tri F B B) B F T)) (Base6.trans meet nest pullF
  (carry _ _ F T (nest F B B B F)) (carry _ _ F T (Base6.n23 carry pullF pullB meet nest F B B B F)))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (carry _ _ F T (Base6.exch_of carry pullF pullB meet nest eFBT F))
  (carry _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B T F)))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (nest F B (tri B B T) F T)) (Base6.c1_of carry pullF pullB meet nest _ _ F T
  (Base6.exch_of carry pullF pullB meet nest eFBT T))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B B T T)) (Base6.symm meet nest pullF (nest B B B T T)))))))))))) (pullB B
  B B F (pullB T T (tri B B B) (tri F B B) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (pullB F T (tri (tri B B B) T T) (tri F F (tri
  B B B)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry
  pullF pullB meet nest _ _ F T (nest B B B T T)) (Base6.c1_of carry pullF pullB meet nest _ _ F T (Base6.n23 carry
  pullF pullB meet nest B B B T T))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F T
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eFBT)) T))) (nest F B (tri B B T) F T))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry
  _ _ F T (Base6.n23 carry pullF pullB meet nest B B B T F)) (carry _ _ F T (Base6.symm meet nest pullF (Base6.exch_of
  carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT)) F)))) (Base6.trans meet
  nest pullF (carry _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B B F)))
  (Base6.symm meet nest pullF (nest F F (tri B B B) F T)))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F F B B B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F B B B)) (Base6.c1_of carry
  pullF pullB meet nest _ _ B B (pullB T T (tri F F B) (tri T F F) (Base6.trans meet nest pullF (pullF F F (tri (tri F
  F B) T T) (tri T (tri F F T) T) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F F (tri F F B) T T)) (Base6.trans meet nest pullF (carry _ _ F T (pullB F B (tri F (tri F F B) T)
  (tri F T (tri F F T)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest F (tri F F B) T F B) (Base6.n23 carry pullF pullB meet nest F (tri F F B) T F B))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F (tri F F B) h) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri F F B) F T B)) (Base6.symm meet nest
  pullF (nest F (tri F F B) F T B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry
  pullF pullB meet nest _ _ T B (Base6.n23 carry pullF pullB meet nest F F F B F)) (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) F))) (nest T F (tri F F F) T B))) (Base6.trans
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T F (tri F F F) T B) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T F (nest F F F T B)) (Base6.c3_of carry pullF pullB meet nest _ _ T F
  (Base6.n23 carry pullF pullB meet nest F F F T B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) B)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F B F (tri F F
  B))) (Base6.symm meet nest pullF (nest T F B F (tri F F B))))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ F (tri F F B) h) (Base6.trans meet nest pullF (nest F T B F (tri F F B)) (Base6.n23 carry pullF
  pullB meet nest F T B F (tri F F B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ F T (Base6.exch_of carry pullF pullB meet nest eBFT B)) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet
  nest pullF h))) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F F T F B))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T
  (Base6.symm meet nest pullF (nest F F T F B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F T (tri F F T) F B)) (Base6.symm meet nest pullF (nest F T (tri F F T) F B)))))))))
  (Base6.n23 carry pullF pullB meet nest F F T (tri F F T) T)))) (Base6.symm meet nest pullF (nest T F F T T)))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullB B T (tri F (tri F T B)
  B) (tri (tri T F F) B B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (nest T F
  F B B)) (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.n23 carry pullF pullB meet nest T F F B B)))
  (Base6.trans meet nest pullF (nest T F (tri F B B) B T) (Base6.n23 carry pullF pullB meet nest T F (tri F B B) B
  T))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F
  (nest F B B B T)) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.n23 carry pullF pullB meet nest F B B B
  T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.exch_of carry pullF pullB
  meet nest eFBT T)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F B B (tri B T T))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest T F B B (tri B T T))) (Base6.c1_of carry pullF pullB meet nest _ _ B (tri B T T) h)) (Base6.trans meet nest
  pullF (nest F T B B (tri B T T)) (Base6.n23 carry pullF pullB meet nest F T B B (tri B T T)))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT)) T)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T F B (tri B B T)))) (Base6.trans meet nest
  pullF (carry _ _ F (tri B B T) h) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F (tri F T B) B B T)) (Base6.symm meet nest pullF (nest F (tri F T B) B B T)))))))))) (Base6.symm
  meet nest pullF (nest F F T B B))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B B
  (Base6.symm meet nest pullF (pullB F B (tri B F F) (tri F F T) (Base6.symm meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (pullF F T (tri B F (tri F F B)) (tri (tri F F T) F B) (Base6.symm meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (nest F F
  T F B)) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.n23 carry pullF pullB meet nest F F T F B)))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.c3_of carry pullF pullB meet
  nest _ _ F F h)) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry
  pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) B)))))))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F F B)) (Base6.symm meet nest
  pullF (nest B F F F B)))))))) (Base6.trans meet nest pullF (nest B F F B B) (carry _ _ B B (pullB T T (tri F F B)
  (tri T F F) (Base6.trans meet nest pullF (pullF F F (tri (tri F F B) T T) (tri T (tri F F T) T) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F F B) T T)) (Base6.trans
  meet nest pullF (carry _ _ F T (pullB F B (tri F (tri F F B) T) (tri F T (tri F F T)) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F (tri F F B) T F B)
  (Base6.n23 carry pullF pullB meet nest F (tri F F B) T F B)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ F (tri F F B) h) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F (tri F F B) F T B)) (Base6.symm meet nest pullF (nest F (tri F F B) F T B))))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.n23 carry pullF
  pullB meet nest F F F B F)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T B
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eTFB)) F))) (nest T F (tri F F F) T B))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
  nest T F (tri F F F) T B) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (nest F F F
  T B)) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.n23 carry pullF pullB meet nest F F F T B))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ T F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eBFT)) B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest T F B F (tri F F B))) (Base6.symm meet nest pullF (nest T F B F (tri F F B)))))
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F (tri F F B) h) (Base6.trans meet nest
  pullF (nest F T B F (tri F F B)) (Base6.n23 carry pullF pullB meet nest F T B F (tri F F B))))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.exch_of carry pullF
  pullB meet nest eBFT B)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.c3_of
  carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF h))) (Base6.c3_of carry pullF pullB meet nest _ _ F
  T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T F B))))) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (nest F F T F B))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T (tri F F T) F B)) (Base6.symm meet
  nest pullF (nest F T (tri F F T) F B))))))))) (Base6.n23 carry pullF pullB meet nest F F T (tri F F T) T))))
  (Base6.symm meet nest pullF (nest T F F T T))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B T F F B)) (Base6.c1_of carry pullF pullB meet nest
  _ _ F B (pullB B B (tri B T F) (tri F B T) (pullF F F (tri (tri B T F) B B) (tri (tri F B T) B B) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri B T F) B B)) (Base6.trans
  meet nest pullF (carry _ _ F B (pullF F F (tri F (tri B T F) B) (tri F (tri F B T) B) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ F F (Base6.n23 carry pullF pullB meet nest F B T F B)) (Base6.c3_of carry pullF pullB meet nest
  _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F B h))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B F T B))) (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (nest F B F T B)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F B F) T B))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F (tri F B F) T B)) (Base6.trans meet nest
  pullF (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
  meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) F))) (nest T F (tri F F F) T B)))
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F (tri F F F) T B) (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (nest F F F T B)) (Base6.c3_of carry pullF pullB meet nest _
  _ T F (Base6.n23 carry pullF pullB meet nest F F F T B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) B)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F B F (tri F F B)))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest T F B F (tri F F B))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ F (tri F F B) h) (nest F T B F (tri F F B))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F T B F (tri F F B)) (Base6.trans meet nest pullF (Base6.c3_of
  carry pullF pullB meet nest _ _ F T (Base6.exch_of carry pullF pullB meet nest eBFT B)) (Base6.c3_of carry pullF
  pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T B)))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T F (tri F F T)
  B)) (Base6.trans meet nest pullF (carry _ _ F B (Base6.exch_of carry pullF pullB meet nest eTFB T)) (Base6.n23 carry
  pullF pullB meet nest F F F (tri F B T) B)))))))) (Base6.n23 carry pullF pullB meet nest F F (tri F B T) B B)))))))
  (Base6.trans meet nest pullF (pullF F F (tri (tri F B T) F B) (tri F (tri F B T) B) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ F F (nest F B T F B)) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.n23 carry pullF
  pullB meet nest F B T F B))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F
  (Base6.c3_of carry pullF pullB meet nest _ _ F B h)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
  meet nest _ _ F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B F T B))) (Base6.c3_of carry
  pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (nest F B F T B)))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F B F) T
  B)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F (tri F B F) T B)) (Base6.c1_of carry pullF
  pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eTFB)) F))))) (Base6.trans meet nest pullF (nest T F (tri F F F) T B) (Base6.trans
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T F (tri F F F) T B) (Base6.c3_of carry pullF pullB meet nest
  _ _ T F (nest F F F T B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.n23 carry pullF pullB meet nest F F F T B)) (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF (Base6.exch_of carry
  pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) B))) (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest T F B F (tri F F B))))) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest T F B F (tri F F B))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F
  (tri F F B) h) (nest F T B F (tri F F B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23
  carry pullF pullB meet nest F T B F (tri F F B)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
  nest _ _ F T (Base6.exch_of carry pullF pullB meet nest eBFT B)) (Base6.c3_of carry pullF pullB meet nest _ _ F T
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T B))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T F (tri F F T) B)) (Base6.trans meet nest
  pullF (carry _ _ F B (Base6.exch_of carry pullF pullB meet nest eTFB T)) (Base6.n23 carry pullF pullB meet nest F F
  F (tri F B T) B))))))) (Base6.symm meet nest pullF (nest F F B T B)))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T B (pullB T T (tri F F B) (tri T F F) (Base6.trans
  meet nest pullF (pullF F F (tri (tri F F B) T T) (tri T (tri F F T) T) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F F B) T T)) (Base6.trans meet nest pullF (carry _ _ F T
  (pullB F B (tri F (tri F F B) T) (tri F T (tri F F T)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F (tri F F B) T F B) (Base6.n23 carry pullF pullB
  meet nest F (tri F F B) T F B)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F (tri F F
  B) h) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri F F B)
  F T B)) (Base6.symm meet nest pullF (nest F (tri F F B) F T B))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.n23 carry pullF pullB meet nest F F F B F))
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) F))) (nest
  T F (tri F F F) T B))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F (tri F F F) T B)
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (nest F F F T B)) (Base6.c3_of carry
  pullF pullB meet nest _ _ T F (Base6.n23 carry pullF pullB meet nest F F F T B)))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eBFT)) B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest T F B F (tri F F B))) (Base6.symm meet nest pullF (nest T F B F (tri F F B))))) (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ F (tri F F B) h) (Base6.trans meet nest pullF (nest F T B F (tri F F
  B)) (Base6.n23 carry pullF pullB meet nest F T B F (tri F F B))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.exch_of carry pullF pullB meet nest eBFT B))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.c3_of carry pullF pullB meet
  nest _ _ F F (Base6.symm meet nest pullF h))) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest F F T F B))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ F T (Base6.symm meet nest pullF (nest F F T F B))) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F T (tri F F T) F B)) (Base6.symm meet nest pullF (nest F T (tri F
  F T) F B))))))))) (Base6.n23 carry pullF pullB meet nest F F T (tri F F T) T)))) (Base6.symm meet nest pullF (nest T
  F F T T))))) (nest T F F T B)) (Base6.trans meet nest pullF (carry _ _ T B (Base6.symm meet nest pullF (pullB F B
  (tri B F F) (tri F F T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullF
  F T (tri B F (tri F F B)) (tri (tri F F T) F B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (nest F F T F B)) (Base6.c3_of carry
  pullF pullB meet nest _ _ F T (Base6.n23 carry pullF pullB meet nest F F T F B))) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.c3_of carry pullF pullB meet nest _ _ F F h)) (Base6.c3_of
  carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) B)))))))) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F F B)) (Base6.symm meet nest pullF (nest B F F F
  B)))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T B F F B) (Base6.c3_of carry pullF
  pullB meet nest _ _ T B (pullB T T (tri F F B) (tri T F F) (Base6.trans meet nest pullF (pullF F F (tri (tri F F B)
  T T) (tri T (tri F F T) T) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F F (tri F F B) T T)) (Base6.trans meet nest pullF (carry _ _ F T (pullB F B (tri F (tri F F B) T) (tri F
  T (tri F F T)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (nest F (tri F F B) T F B) (Base6.n23 carry pullF pullB meet nest F (tri F F B) T F B)) (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F (tri F F B) h) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri F F B) F T B)) (Base6.symm meet nest pullF
  (nest F (tri F F B) F T B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ T B (Base6.n23 carry pullF pullB meet nest F F F B F)) (Base6.trans meet nest pullF (Base6.c1_of
  carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) F))) (nest T F (tri F F F) T B))) (Base6.trans meet
  nest pullF (Base6.n23 carry pullF pullB meet nest T F (tri F F F) T B) (Base6.trans meet nest pullF (Base6.c3_of
  carry pullF pullB meet nest _ _ T F (nest F F F T B)) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.n23
  carry pullF pullB meet nest F F F T B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF (Base6.exch_of carry
  pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) B))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F B F (tri F F B))) (Base6.symm meet nest
  pullF (nest T F B F (tri F F B))))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F (tri
  F F B) h) (Base6.trans meet nest pullF (nest F T B F (tri F F B)) (Base6.n23 carry pullF pullB meet nest F T B F
  (tri F F B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _
  _ F T (Base6.exch_of carry pullF pullB meet nest eBFT B)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ F T (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF h)))
  (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  F F T F B))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest
  pullF (nest F F T F B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest F T (tri F F T) F B)) (Base6.symm meet nest pullF (nest F T (tri F F T) F B))))))))) (Base6.n23 carry pullF
  pullB meet nest F F T (tri F F T) T)))) (Base6.symm meet nest pullF (nest T F F T T)))))))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest T B T F F)) (carry _ _ T F (pullB B B (tri B T F) (tri F B T) (pullF F
  F (tri (tri B T F) B B) (tri (tri F B T) B B) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F F (tri B T F) B B)) (Base6.trans meet nest pullF (carry _ _ F B (pullF F F (tri F (tri
  B T F) B) (tri F (tri F B T) B) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.n23 carry pullF pullB
  meet nest F B T F B)) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _
  F B h))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F B F T B))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
  nest _ _ F F (Base6.symm meet nest pullF (nest F B F T B))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F F (tri F B F) T B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (nest F F (tri F B F) T B)) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T B
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eTFB)) F))) (nest T F (tri F F F) T B))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
  nest T F (tri F F F) T B) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (nest F F F
  T B)) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.n23 carry pullF pullB meet nest F F F T B))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ T F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eBFT)) B))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F
  B F (tri F F B)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T F B F (tri F F B))) (Base6.trans
  meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F (tri F F B) h) (nest F T B F (tri F F B)))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F T B F (tri F F
  B)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.exch_of carry pullF pullB
  meet nest eBFT B)) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest F F F T B))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F T F (tri F F T) B)) (Base6.trans meet nest pullF (carry _ _ F B (Base6.exch_of carry pullF pullB
  meet nest eTFB T)) (Base6.n23 carry pullF pullB meet nest F F F (tri F B T) B)))))))) (Base6.n23 carry pullF pullB
  meet nest F F (tri F B T) B B))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T F B T F))
  (Base6.c1_of carry pullF pullB meet nest _ _ T F h))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (pullB B T (tri (tri F T B) T F) (tri (tri T F B) F T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.c1_of carry pullF pullB meet nest _ _ T F (Base6.symm meet
  nest pullF h))) (nest (tri T F B) T F B T)) (Base6.trans meet nest pullF (carry _ _ (tri T F B) T h) (Base6.symm
  meet nest pullF (nest (tri T F B) F T B T))))) (nest T F B F T)) (Base6.trans meet nest pullF (carry _ _ T T
  (Base6.symm meet nest pullF (pullB F F (tri B F F) (tri F B F) (Base6.symm meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (pullF T T (tri B (tri F F F) F) (tri (tri F B F) F F) (Base6.symm meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri F B F) F
  F)) (Base6.trans meet nest pullF (carry _ _ T F (Base6.symm meet nest pullF (pullB F B (tri T B (tri F F F)) (tri T
  (tri F B F) F) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F B (Base6.n23 carry pullF pullB meet nest T F B F F))
  (Base6.trans meet nest pullF (nest T F (tri B F F) F B) (Base6.n23 carry pullF pullB meet nest T F (tri B F F) F
  B))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (nest B F F F B)) (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.n23 carry pullF pullB meet nest B F F F B))
  (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.exch_of carry pullF pullB meet nest eBFT B))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.c3_of carry
  pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ T F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T F B))) (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F (tri F T F) B)))) (Base6.trans meet nest pullF (carry _
  _ T B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm
  meet nest pullF eBFT)) F))) (Base6.trans meet nest pullF (carry _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest B F F F F))) (Base6.symm meet nest pullF (nest T B (tri F F F) F B)))))))))) (Base6.n23 carry
  pullF pullB meet nest T T B (tri F F F) F)))))) (Base6.symm meet nest pullF (nest B F F F F))))))) (Base6.trans meet
  nest pullF (carry _ _ T T (pullB F B (tri B F F) (tri F F T) (Base6.trans meet nest pullF (pullF F T (tri (tri B F
  F) F B) (tri F F (tri T F B)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ F T (nest B F F F B)) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.n23 carry pullF
  pullB meet nest B F F F B))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T
  (Base6.exch_of carry pullF pullB meet nest eBFT B)) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.c3_of
  carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF h)))))) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T F B)) (Base6.symm meet nest pullF (nest F F T F B))))))
  (Base6.symm meet nest pullF (nest T F F T T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (pullB T T
  (tri F F B) (tri T F F) (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullF F F (tri (tri F F B) T T)
  (tri (tri T F F) T T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F F (tri T F F) T T)) (Base6.trans meet nest pullF (carry _ _ F T (Base6.symm
  meet nest pullF (pullB F B (tri F (tri F F B) T) (tri F (tri T F F) T) (Base6.symm meet nest pullF (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F (tri T F
  F) T F B) (Base6.n23 carry pullF pullB meet nest F (tri T F F) T F B)) (Base6.trans meet nest pullF (Base6.c3_of
  carry pullF pullB meet nest _ _ F (tri T F F) h) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest
  F T F F (tri F T B)) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.exch_of
  carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) B)))))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T B F
  (tri F F B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F T B F (tri F F B))) (Base6.c1_of
  carry pullF pullB meet nest _ _ F (tri F F B) (Base6.symm meet nest pullF h)))) (Base6.trans meet nest pullF (nest T
  F B F (tri F F B)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F B F (tri F F B))
  (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.exch_of carry pullF pullB meet nest eBFT B))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ T F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T B))) (Base6.c3_of
  carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF (nest F F F T B)))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F (tri F F F) T B)) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest T F (tri F F F) T B)) (Base6.c1_of carry pullF pullB meet nest _ _ T B
  (Base6.exch_of carry pullF pullB meet nest eTFB F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  F F F B F))) (Base6.trans meet nest pullF (nest F (tri F F B) F T B) (Base6.n23 carry pullF pullB meet nest F (tri F
  F B) F T B))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F (tri F F B) (Base6.symm
  meet nest pullF h)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  F (tri F F B) T F B)) (Base6.symm meet nest pullF (nest F (tri F F B) T F B))))))))))) (Base6.n23 carry pullF pullB
  meet nest F F (tri F F B) T T)))))))))) (nest F F B T T)) (Base6.trans meet nest pullF (carry _ _ F T (Base6.symm
  meet nest pullF (pullB B B (tri B T F) (tri F B T) (Base6.symm meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (pullF F F (tri B (tri T F B) B) (tri (tri F B T) B B) (Base6.symm meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F B T) B
  B)) (Base6.trans meet nest pullF (carry _ _ F B (Base6.symm meet nest pullF (pullF F F (tri F B (tri T F B)) (tri F
  (tri F B T) B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F
  F (tri F B T) B)) (carry _ _ F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm
  meet nest pullF (Base6.symm meet nest pullF eTFB)) T)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F T F (tri F F T) B) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T
  (Base6.n23 carry pullF pullB meet nest F F F T B)) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet
  nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT))
  B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F T B F (tri F F B))) (Base6.symm meet nest pullF (nest F T B F (tri F F B)))) (Base6.trans meet
  nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ F (tri F F B) (Base6.symm meet nest pullF h)) (Base6.trans
  meet nest pullF (nest T F B F (tri F F B)) (Base6.n23 carry pullF pullB meet nest T F B F (tri F F B))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ T F (Base6.exch_of carry pullF pullB meet nest eBFT B)) (Base6.c3_of carry pullF pullB meet nest
  _ _ T F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T B)))) (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF (nest F F F T B))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F (tri F F F) T B)) (Base6.symm
  meet nest pullF (nest T F (tri F F F) T B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.exch_of carry pullF pullB meet nest eTFB F)) (Base6.trans
  meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F F F B F))) (nest F (tri F F B) F T B))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F (tri F F B) F T B) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F (tri F F
  B) (Base6.symm meet nest pullF h)) (Base6.n23 carry pullF pullB meet nest F F F B (tri T F B))))))))))) (Base6.n23
  carry pullF pullB meet nest F F B (tri T F B) B)))))) (Base6.symm meet nest pullF (nest B T F B B))))))) (pullB B B
  (tri F (tri B T F) T) (tri (tri F B T) T F) (Base6.trans meet nest pullF (pullF T T (tri (tri F (tri B T F) T) B B)
  (tri (tri F B T) (tri T F B) B) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T
  (Base6.c1_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (nest F B T F T)))) (Base6.trans meet
  nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (nest (tri F B T) F T B B)) (Base6.c3_of carry pullF
  pullB meet nest _ _ T T (carry _ _ (tri F B T) B (Base6.symm meet nest pullF h)))))) (Base6.symm meet nest pullF
  (nest (tri F B T) T F B B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F B T T F)
  (Base6.n23 carry pullF pullB meet nest F B T T F)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
  nest _ _ F B (Base6.symm meet nest pullF (pullB T B (tri B T T) (tri T T F) (Base6.symm meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (pullF F T (tri B T (tri T T B)) (tri (tri T T F) T B) (Base6.symm meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F
  T (nest T T F T B)) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.n23 carry pullF pullB meet nest T T F T
  B))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.c3_of carry pullF pullB
  meet nest _ _ T T (Base6.symm meet nest pullF h))) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet
  nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF))
  B)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T T T
  B)) (Base6.symm meet nest pullF (nest B T T T B)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F B B T T)) (Base6.symm meet nest pullF (nest F B B T T)))))))))))

include carry pullF pullB eFTB eBFT eTBF eFBT meet nest in
/-- `TBF ~ BTF` ties `T` and `F`: `col3_TFB_FTB` at the letters renamed -/
theorem col3_TBF_BTF (h : K (tri T B F) (tri B T F)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_TFB_FTB (F := B) (B := F) (T := T) carry pullF pullB eFTB eTBF eFBT eBFT meet
    nest h))))

include carry pullF pullB eBTF eTFB eTBF eFBT meet nest in
/-- `FBT ~ BFT` ties `T` and `F`: `col3_TFB_FTB` at the letters renamed -/
theorem col3_FBT_BFT (h : K (tri F B T) (tri B F T)) : K T F :=
  (MetaClose.collapse_third (F := B) (B := T) (T := F) carry pullF pullB meet nest eTFB (Base6.symm meet nest pullF
    (col3_TFB_FTB (F := B) (B := T) (T := F) carry pullF pullB eTFB eFBT eTBF eBTF meet nest h)))

include carry pullF pullB eBTF eFTB eTBF eFBT meet nest in
/-- `TFB ~ FBT` ties `T` and `F` -/
theorem col3_TFB_FBT (h : K (tri T F B) (tri F B T)) : K T F :=
  (Base6.symm meet nest pullF (pullB B B F T (Base6.symm meet nest pullF (Base6.symm meet nest pullF (pullB B F (tri F
  B B) (tri T B B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (nest T B B B F) (Base6.n23 carry pullF pullB meet nest T B B B F)) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T B (pullB T T (tri B B F) (tri B F B) (pullF T T (tri (tri B B F) T T)
  (tri (tri B F B) T T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T (tri B B F) T T)) (carry _ _ T T (pullF T T (tri T (tri B B F) T) (tri
  (tri T B F) B T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (nest T B B F T)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T B B) F
  T)) (Base6.symm meet nest pullF (nest T T (tri T B B) F T)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF
  pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest
  pullF (Base6.symm meet nest pullF eFTB)) B))) (Base6.trans meet nest pullF (nest F T (tri T T B) F T) (carry _ _ F T
  (Base6.n23 carry pullF pullB meet nest T T T B F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (carry _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF
  (Base6.symm meet nest pullF eFTB)) F))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T
  (tri T T F) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.n23 carry pullF pullB meet nest T T T F T))))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF)) T)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B T (tri T T
  T))) (carry _ _ F (tri T T T) (Base6.symm meet nest pullF h)))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F T F B (tri T T T)) (Base6.trans
  meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F B T T T))) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (nest F B
  T T T))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.c1_of carry pullF
  pullB meet nest _ _ T T (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
  meet nest _ _ F T (nest T F B T T)) (Base6.c3_of carry pullF pullB meet nest _ _ F T (carry _ _ T T (Base6.symm meet
  nest pullF h)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
  nest _ _ F T (Base6.symm meet nest pullF (nest T T F B T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F T (tri T T F) B T)) (Base6.symm meet nest pullF (nest F T (tri T T F) B
  T)))) (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (Base6.exch_of carry pullF pullB
  meet nest eFTB F)) (Base6.trans meet nest pullF (nest T T (tri T B F) B T) (Base6.n23 carry pullF pullB meet nest T
  T (tri T B F) B T))))))))) (Base6.trans meet nest pullF (carry _ _ T T (nest T B F B T)) (Base6.n23 carry pullF
  pullB meet nest T T (tri B F B) T T)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (pullF T T (tri F
  B (tri T B B)) (tri T B (tri B F B)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B B F B))) (Base6.trans meet nest pullF
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (nest T B B F B))) (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri T B B) F B)))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (nest T T (tri T B B) F B)) (Base6.c1_of carry pullF pullB meet nest _ _
  F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm
  meet nest pullF eFTB)) B)))) (Base6.trans meet nest pullF (nest F T (tri T T B) F B) (carry _ _ F B (Base6.n23 carry
  pullF pullB meet nest T T T B F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ F B
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet
  nest pullF eFTB)) F))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T (tri T T F) B)
  (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.n23 carry pullF pullB meet nest T T T F B)))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest
  pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF)) B)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B T (tri T T B)))) (Base6.trans meet nest
  pullF (carry _ _ F (tri T T B) (Base6.symm meet nest pullF h)) (Base6.n23 carry pullF pullB meet nest F T F B (tri T
  T B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B T T B)))
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (nest F B
  T T B))) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.c1_of carry pullF pullB meet nest _ _ T B
  (Base6.symm meet nest pullF h))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry
  pullF pullB meet nest _ _ F T (nest T F B T B)) (Base6.c3_of carry pullF pullB meet nest _ _ F T (carry _ _ T B
  (Base6.symm meet nest pullF h)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F T T (tri T F B) B)) (carry _ _ F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
  meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF)) B)))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F B T (tri T T B) B))
  (Base6.c1_of carry pullF pullB meet nest _ _ (tri T T B) B (Base6.symm meet nest pullF h))) (Base6.trans meet nest
  pullF (nest T F B (tri T T B) B) (carry _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F
  B T T B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T B (Base6.symm meet nest pullF
  (nest F B T T B))) (Base6.n23 carry pullF pullB meet nest T (tri F B T) T B B)) (Base6.trans meet nest pullF (carry
  _ _ T (tri T B B) (Base6.symm meet nest pullF h)) (Base6.n23 carry pullF pullB meet nest T T F B (tri T B
  B)))))))))) (pullF T T (tri F B (tri T B B)) (tri (tri T B F) B B) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F B
  (tri T B B))) (Base6.trans meet nest pullF (carry _ _ T (tri T B B) h) (Base6.symm meet nest pullF (nest T F B T
  (tri T B B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _
  _ T (tri T B B) h) (nest F B T T (tri T B B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F (tri B T T) T B B)) (carry _ _ F B (nest B T T T B))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ F B (Base6.n23 carry pullF pullB meet nest B T T T B)) (Base6.trans meet
  nest pullF (carry _ _ F B (Base6.exch_of carry pullF pullB meet nest eBTF B)) (carry _ _ F B (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest T T T F B))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest F T (tri T T F) B B)) (Base6.c1_of carry pullF pullB meet nest _ _ B B
  (Base6.exch_of carry pullF pullB meet nest eFTB F))) (Base6.trans meet nest pullF (nest T T (tri T B F) B B)
  (Base6.n23 carry pullF pullB meet nest T T (tri T B F) B B))))))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (pullB B T (tri (tri B B B) T F) (tri (tri T B F) B B) (Base6.symm meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.c1_of carry pullF pullB meet nest _ _ B T (nest T B F B B)) (Base6.c1_of carry pullF pullB meet nest _
  _ B T (Base6.n23 carry pullF pullB meet nest T B F B B))) (Base6.trans meet nest pullF (nest T B (tri F B B) B T)
  (Base6.n23 carry pullF pullB meet nest T B (tri F B B) B T))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (nest F B B B T)) (Base6.c3_of carry pullF pullB meet nest _
  _ T B (Base6.n23 carry pullF pullB meet nest F B B B T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
  pullB meet nest _ _ T B (Base6.exch_of carry pullF pullB meet nest eFBT T)) (Base6.c3_of carry pullF pullB meet nest
  _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B T T)))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B
  (Base6.symm meet nest pullF (nest B B B T T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T
  B (tri B B B) T T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T B (tri B B B) T T))
  (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.exch_of carry pullF pullB meet nest eTBF B)))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest B B B F B))) (Base6.c1_of carry pullF pullB meet nest _ _ T T
  (Base6.symm meet nest pullF (nest B B B F B)))) (Base6.trans meet nest pullF (nest (tri B B B) F B T T) (Base6.trans
  meet nest pullF (carry _ _ (tri B B B) T (Base6.symm meet nest pullF h)) (Base6.symm meet nest pullF (nest (tri B B
  B) T F B T)))))))))) (Base6.trans meet nest pullF (nest B B B T F) (Base6.n23 carry pullF pullB meet nest B B B T
  F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm
  meet nest pullF (Base6.symm meet nest pullF eFBT)) F)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F B B B F)) (Base6.symm meet nest pullF (nest F B B B F))))))))))))

include carry pullF pullB eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TFB ~ BTF` ties `T` and `F`: `col3_TFB_FBT` at the letters renamed -/
theorem col3_TFB_BTF (h : K (tri T F B) (tri B T F)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (col3_TFB_FBT (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBFT eTFB meet nest (Base6.symm meet nest
    pullF h))))

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `TBF ~ FTB` ties `T` and `F`: `col3_TFB_FBT` at the letters renamed -/
theorem col3_TBF_FTB (h : K (tri T B F) (tri F T B)) : K T F :=
  (Base6.symm meet nest pullF (col3_TFB_FBT (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFBT eTBF meet nest
    (Base6.symm meet nest pullF h)))

include carry pullF pullB eBTF eFTB eTFB eBFT meet nest in
/-- `TBF ~ BFT` ties `T` and `F`: `col3_TFB_FBT` at the letters renamed -/
theorem col3_TBF_BFT (h : K (tri T B F) (tri B F T)) : K T F :=
  (Base6.symm meet nest pullF (MetaClose.collapse_third (F := B) (B := F) (T := T) carry pullF pullB meet nest eFTB
    (Base6.symm meet nest pullF (col3_TFB_FBT (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTFB eBFT meet
    nest h))))

include carry pullF pullB eBTF eBFT eTBF eFBT meet nest in
/-- `FTB ~ BFT` ties `T` and `F`: `col3_TFB_FBT` at the letters renamed, and the exchange at `F` ties `T` -/
theorem col3_FTB_BFT (h : K (tri F T B) (tri B F T)) : K T F :=
  (collapse_third_back (F := T) (B := B) (T := F) carry pullF pullB eBFT meet nest (col3_TFB_FBT (F := F) (B := T) (T
    := B) carry pullF pullB eTBF eFBT eBTF (RG.Any3.of_BFT_BTF_TBF_FTB carry pullF pullB meet nest eBFT eBTF eTBF)
    meet nest (Base6.symm meet nest pullF h)))

include carry pullF pullB eTFB eBFT eTBF eFBT meet nest in
/-- `FBT ~ BTF` ties `T` and `F`: `col3_TFB_FBT` at the letters renamed, and the exchange at `F` ties `T` -/
theorem col3_FBT_BTF (h : K (tri F B T) (tri B T F)) : K T F :=
  (collapse_third_back (F := T) (B := B) (T := F) carry pullF pullB eBFT meet nest (Base6.symm meet nest pullF
    (col3_TFB_FBT (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT (RG.Any3.of_FBT_TBF_TFB_FTB carry pullF pullB
    meet nest eFBT eTBF eTFB) (RG.Any3.of_FBT_TBF_TFB_BTF carry pullF pullB meet nest eFBT eTBF eTFB) meet nest h)))

end Lines
end Six
end Collapse
end Tristar3
