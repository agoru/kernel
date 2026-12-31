module

prelude
public import Base6
public import ENative
public import SpineSix
public import MetaClose
public import ClosingPairs

/-! Two words `u`, `v` put in two places, or in all three, of one operation. The letters `T`, `F`, `B` are the `x`,
`y`, `z` of the comments.

- `p13_UV_ABC`: the tie `[U [A B C] U] ~ [V [A B C] V]` gives `U ~ V`, for two letters `U`, `V`, at 19 of the 27 words
  `[A B C]` of three letters for each pair.
- `p123_UUU_VVV`: the tie of `[u u u]` and `[v v v]` gives `u ~ v`, at 63 pairs of words `u`, `v` of three letters.

Each theorem is a derivation over the eleven lines, its premise a hypothesis of that theorem alone, so each is a derived
rule. The first ones are chains of clauses (`a.bbb ~ bbb.c`, each letter passing the cube of another), sixth powers of
two letters exchanged, nestings and the premise, beside a power of one letter that the cancellations take off. The
others are these at other letters. -/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Tristar3
namespace PlaceRules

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
/-- `F` and `T` on the two sides of `FFF` -/
theorem p13_FT_FFF (h : K (tri F (tri F F F) F) (tri T (tri F F F) T)) :
    K F T :=
  pullB (tri (tri B B B) B B) (tri (tri B B B) B B) _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri B B B) B B (tri (tri B B B) B B))
  (MetaClose.k3 carry pullF pullB meet nest F (tri B B B) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
  meet nest B B (Base6.glue_of carry pullF pullB meet nest B B B B B)) (Base6.trans meet nest pullF (ThmEN.lapF carry
  pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest B) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T T B))))))) (Base6.trans meet nest pullF (Base6.n23
  carry pullF pullB meet nest F B B B (tri T T (tri T (tri T T T) B))) (Base6.trans meet nest pullF (Base6.exch_of
  carry pullF pullB meet nest eFBT (tri T T (tri T (tri T T T) B))) (MetaClose.k3 carry pullF pullB meet nest B B
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri T T T) B)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T T (tri T T (tri T T T)) B))) (Base6.trans
  meet nest pullF (carry _ _ B B (Base6.trans meet nest pullF (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT
  eTBF meet nest T) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F (tri F F T)))))
  (Base6.symm meet nest pullF (nest B F (tri F F F) (tri F F T) B)))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri F F T) B (Base6.trans meet nest pullF (Base6.exch_of carry
  pullF pullB meet nest eBFT F) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F T F))))
  (nest (tri F F F) T F (tri F F T) B)) (Base6.trans meet nest pullF (carry _ _ (tri F F F) B (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F F T)) (Base6.symm meet nest pullF
  h))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri F F F) F (tri F F F) F B)) (MetaClose.k1
  carry pullF pullB meet nest F B (Base6.trans meet nest pullF (nest F F F F (tri F F F)) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F (tri F F F) F F F)) (MetaClose.k1 carry
  pullF pullB meet nest F F h)))))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest B B (tri (tri T (tri F F F) T) F F) F B)) (carry _ _ B B
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest B (tri T (tri F F F) T) F F F)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F
  (Base6.symm meet nest pullF (nest B T (tri F F F) T F))) (Spine.Six.flip4FB carry pullF pullB meet nest eTFB (tri B
  T (tri F F F))))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F B (nest B T (tri F F F) F
  F)) (Base6.trans meet nest pullF (nest B (tri T (tri F F F) F) F F B) (carry _ _ B B (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.symm meet nest pullF (nest T F F F
  F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest
  (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest T) T)) (Base6.glue_of carry pullF pullB meet
  nest (tri T T T) T T T T))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T T T (tri T T
  T)) (Base6.trans meet nest pullF (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest T)
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F (tri F F T)))))))))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B F (tri F F F) (tri F F T) B))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri F F T) B (Base6.trans meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eBFT F) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
  nest F F F T F)))) (nest (tri F F F) T F (tri F F T) B))) (Base6.trans meet nest pullF (carry _ _ (tri F F F) B
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F F T))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF h) (Base6.n23 carry pullF pullB meet nest F F F F F))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri F F F) F F (tri F F F) B)) (MetaClose.k1 carry
  pullF pullB meet nest (tri F F F) B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F F F F F) h)
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F F T) (Base6.exch_of carry pullF pullB meet
  nest eTFB T)))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B (tri F F (tri F B T)) (tri F
  F F) B B)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ B (tri F F F) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F F F B T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B
  F (tri F F B) T (tri F F F))) (MetaClose.k1 carry pullF pullB meet nest T (tri F F F) (Base6.exch_of carry pullF
  pullB meet nest eBFT B)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest (tri F F (tri F T B)) T F F F)) (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet
  nest eTFB (tri F F (tri F T B))) (MetaClose.k1 carry pullF pullB meet nest F B (Base6.trans meet nest pullF (nest F
  F (tri F T B) F F) (Base6.trans meet nest pullF (carry _ _ F F (Base6.n23 carry pullF pullB meet nest F F T B F))
  (Base6.symm meet nest pullF (nest F F F (tri T B F) F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (nest (tri F F F) (tri T B F) F F B) (Base6.trans meet nest pullF (carry _ _ (tri F F F) B (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT T) (nest T F F F T))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF h) (Base6.n23 carry pullF pullB meet nest F F F F F))))
  (Base6.symm meet nest pullF (nest (tri F F F) F F (tri F F F) B)))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri F F F) B (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (nest F F F F F) h) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T F F F T))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT T))
  (nest T B F F F))))) (nest T (tri B F F) F (tri F F F) B)) (Base6.trans meet nest pullF (carry _ _ T B (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B F F) F F F F))
  (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest
  T) B))) (Base6.n23 carry pullF pullB meet nest T (tri (tri B B B) B B) B B B)))))) (Base6.glue_of carry pullF pullB
  meet nest T (tri (tri B B B) B B) (tri B B B) B B)))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `T` on the two sides of `FFB` -/
theorem p13_FT_FFB (h : K (tri F (tri F F B) F) (tri T (tri F F B) T)) :
    K F T :=
  pullB (tri (tri F F F) F F) (tri F (tri F F F) (tri F F F)) _ _ (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri (tri F
  F F) F F) F (tri F F F) (tri F F F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest F (tri (tri (tri F F F) F F) F (tri F F F)) F F F)) (carry _ _ F F (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest F (tri F F F) (nest F F F F F)) (Base6.symm meet nest pullF (Base6.glue_of
  carry pullF pullB meet nest (tri F (tri F F F) F) F F F F)))) (Base6.symm meet nest pullF (Spine.Six.flip6FB carry
  pullF pullB meet nest (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest T) (tri F (tri F F F)
  F)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T T (Base6.glue_of carry pullF pullB
  meet nest (tri F (tri F F F) F) T T T T)) (Base6.trans meet nest pullF (nest (tri F (tri F F F) F) T (tri T T T) T
  T) (nest F (tri F F F) F (tri T (tri T T T) T) T))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest F F (tri (tri F F F) F (tri T (tri T T T) T)) T F)) (MetaClose.k1 carry pullF
  pullB meet nest T F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F
  (Base6.glue_of carry pullF pullB meet nest F F F F (tri T (tri T T T) T))) (Base6.symm meet nest pullF (ThmEN.lapF
  carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri T (tri T T T) T)))) (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T
  T (tri T T T) T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri T T (tri T T T))
  T))) (Base6.trans meet nest pullF (carry _ _ T T (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet
  nest T)) (Base6.n23 carry pullF pullB meet nest T F F (tri F F (tri F F T)) T)))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF (tri F (tri F F (tri F F T)) T)))
  (MetaClose.k3 carry pullF pullB meet nest B T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T F (tri F F (tri F F T)) T)) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest (tri T T F) F F (tri F F T) T)) (MetaClose.k1 carry pullF pullB meet nest
  (tri F F T) T (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB T) (Base6.glue_of
  carry pullF pullB meet nest T F F F B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23
  carry pullF pullB meet nest (tri T F (tri F F B)) F F T T) (nest T F (tri F F B) F (tri F T T))) (Base6.trans meet
  nest pullF (carry _ _ T (tri F T T) h) (Base6.n23 carry pullF pullB meet nest T T (tri F F B) T (tri F T T)))))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF (tri (tri
  F F B) T (tri F T T))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T F (nest F F B T (tri F T T)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F (tri F B T) (tri F T T)))) (Base6.trans
  meet nest pullF (carry _ _ T (tri F T T) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of
  carry pullF pullB meet nest eTFB T)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest T F F F T)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT
  T))))) (Base6.n23 carry pullF pullB meet nest T (tri T B F) F F (tri F T T))))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T T (tri T B F) (tri F F (tri F T T)))))) (Base6.trans meet nest pullF
  (carry _ _ T (tri F F (tri F T T)) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB F)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T F T (tri T T F) (tri F F (tri F T T)))) (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T F T) (tri T T F) F F (tri F T T))))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ (tri T F T) (tri F T T)
  (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB T) (Base6.glue_of carry pullF pullB
  meet nest T F F F B))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T F T) (tri T F (tri
  F F B)) F T T))) (Base6.trans meet nest pullF (carry _ _ (tri T F T) T (Base6.trans meet nest pullF (nest T F (tri F
  F B) F T) (Base6.trans meet nest pullF (carry _ _ T T (Base6.trans meet nest pullF h (Base6.n23 carry pullF pullB
  meet nest T F F B T))) (Base6.symm meet nest pullF (nest T T F (tri F B T) T))))) (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest (tri T F T) (tri T T F) (tri F B T) T T) (MetaClose.k3 carry pullF pullB meet
  nest (tri T F T) (tri T T F) (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBTF F)
  (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F T T T F) (Base6.exch_of carry pullF pullB
  meet nest eFTB F))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T F T (tri T T F) (tri T T
  (tri T B F))) (Base6.trans meet nest pullF (carry _ _ T (tri T T (tri T B F)) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F T T T F)) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBTF F)) (nest F B T T T)))) (Base6.n23
  carry pullF pullB meet nest T F (tri B T T) T (tri T T (tri T B F))))) (Base6.trans meet nest pullF (MetaClose.k3
  carry pullF pullB meet nest T F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B T T) T T T (tri T B F)))
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri B T T) T T) T T B F))) (Base6.trans
  meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B F (Spine.Six.flip6FB carry pullF pullB meet nest
  (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest T) B)) (nest (tri (tri B F F) F F) F F B F)))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B F F) F F
  (tri F F B) F) (MetaClose.k3 carry pullF pullB meet nest (tri B F F) F h)) (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest B F F F (tri T (tri F F B) T)) (Base6.exch_of carry pullF pullB meet nest
  eBFT (tri T (tri F F B) T)))))) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB (tri F
  T (tri T (tri F F B) T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B (tri F T (tri T
  (tri F F B) T))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F (tri F F B) F
  T (tri T (tri F F B) T))) (MetaClose.k1 carry pullF pullB meet nest T (tri T (tri F F B) T) h)) (Base6.trans meet
  nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri T (tri F F B) T) T (Base6.symm meet nest pullF (nest T F F
  B T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri T
  (tri F F B) T) T (tri T F F) B T)) (MetaClose.k1 carry pullF pullB meet nest B T (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri F F B) T
  T (tri T F F)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T (tri F F B) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  eBTF F)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B T T T F))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBTF B)) (nest B B T T T))))
  (Base6.symm meet nest pullF (nest T F F B (tri B (tri B T T) T))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T F F) B B (tri B T T) T)) (carry
  _ _ (tri T F F) T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT T)))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (nest (tri T F F) F B (tri B B T) T)) (MetaClose.k1 carry pullF pullB
  meet nest (tri B B T) T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF
  pullB meet nest eTFB T)) (nest T T F F F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (nest (tri T (tri T F F) F) B B T T)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB
  meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T (tri T F F) F B B) (carry _ _ T B
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB T))
  (nest T T F F F)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T T (tri T F F) F B))
  (MetaClose.k1 carry pullF pullB meet nest F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  eBTF F)))))) (nest (tri B T (tri T T F)) F B T T))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest B T (tri T T F) (tri F B T) T) (MetaClose.k3 carry pullF pullB meet nest
  B T (Base6.trans meet nest pullF (nest T T F (tri F B T) T) (Base6.trans meet nest pullF (carry _ _ T T (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F
  F B T)) (Base6.symm meet nest pullF h)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B
  F) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB F))))) (Base6.n23 carry pullF pullB
  meet nest T T F (tri F F F) T))))) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF (tri
  F (tri F F F) T)) (MetaClose.k3 carry pullF pullB meet nest T T (MetaClose.k3 carry pullF pullB meet nest T F
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F F F T)) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT F)) (nest F B F F F))))))))))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T F (tri F (tri B F
  F) F)) B T) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest T F (tri F (tri B F F) F) B T) (Base6.trans meet nest pullF (carry _ _ T T
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri B F F) F B) (MetaClose.k3 carry pullF
  pullB meet nest F F (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB B)))))
  (Base6.symm meet nest pullF (nest T F F (tri (tri B T F) F F) T)))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.n23 carry pullF pullB meet nest (tri T F F) (tri B T F) F F T) (Base6.symm meet nest pullF (nest
  (tri T F F) B T F (tri F F T)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F (tri F F
  T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T F F B T) (Base6.symm meet nest pullF h))
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B F) (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eTFB F))))) (Base6.glue_of carry pullF pullB meet nest T F (tri F F F) F
  (tri F F T)))))) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF (tri (tri F F F) F (tri
  F F T)))))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B T (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (nest F F F F (tri F F T))) (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F (tri F F F) (tri F F T)))) (Base6.trans meet nest pullF
  (carry _ _ T (tri F F T) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB F)
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B F)) h)))
  (Base6.n23 carry pullF pullB meet nest T T (tri F F B) T (tri F F T))))) (Base6.trans meet nest pullF (Base6.exch_of
  carry pullF pullB meet nest eBTF (tri (tri F F B) T (tri F F T))) (MetaClose.k3 carry pullF pullB meet nest T T
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T F (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F F B) T F F T)) (Base6.glue_of carry pullF pullB meet
  nest F F B (tri T F F) T))) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB (tri B (tri
  T F F) T)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B (tri B (tri T F F) T))))))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T F (tri F F B) (tri B (tri T F F) T))) (carry _ _ T (tri B (tri T F F) T)
  (Base6.exch_of carry pullF pullB meet nest eTFB B))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
  nest T F F (tri F B B) (tri B (tri T F F) T)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest
  T F (Base6.n23 carry pullF pullB meet nest F F B B (tri B (tri T F F) T))) (Base6.exch_of carry pullF pullB meet
  nest eTFB (tri B B (tri B (tri T F F) T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest F F (MetaClose.k3 carry pullF pullB meet nest F B (Base6.trans meet nest
  pullF (MetaClose.k3 carry pullF pullB meet nest B B (Base6.symm meet nest pullF (nest B T F F T))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B T F) F T))
  (MetaClose.k1 carry pullF pullB meet nest F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  eFBT F))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F
  B (tri (tri F B (tri B B F)) F T))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F (tri F
  F B) (tri F B (tri B B F)) F T)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F T
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest F (tri F F B) F B (tri B B F))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
  nest B (tri B B F) h) (Base6.glue_of carry pullF pullB meet nest T (tri F F B) T B (tri B B F)))) (Base6.trans meet
  nest pullF (MetaClose.k3 carry pullF pullB meet nest T (tri F F B) (Base6.exch_of carry pullF pullB meet nest eTBF
  F)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri F F B) B
  B (tri B F F))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri (tri F F B) B B) B F
  F)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT
  (tri T (tri (tri F F B) B B) B))) (nest (tri T (tri (tri F F B) B B) B) B F F F))))))))) (Base6.trans meet nest
  pullF (nest (tri T (tri (tri F F B) B B) B) (tri B F F) F T F) (carry _ _ (tri T (tri (tri F F B) B B) B) F
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B)))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri (tri B B F) F F) F (Base6.symm meet nest
  pullF (nest T (tri F F B) B B B))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri (tri T
  (tri F F B) B) B B) (tri B B F) F F F) (Base6.symm meet nest pullF (nest (tri (tri T (tri F F B) B) B B) B B F (tri
  F F F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F
  (tri F F F) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (MetaClose.k1 carry pullF
  pullB meet nest B B (Base6.symm meet nest pullF (nest T F F B B)))) (Base6.symm meet nest pullF (Spine.Six.flip6FB
  carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest T) (tri T F F)))))
  (nest (tri (tri (tri T F F) F F) F F) F F F (tri F F F))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
  pullB meet nest (tri F F F) (tri F F F) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F
  (nest T F F F F)) (nest T (tri F F F) F F F))) (Base6.glue_of carry pullF pullB meet nest T (tri (tri F F F) F F) F
  (tri F F F) (tri F F F))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `T` on the two sides of `FFT` -/
theorem p13_FT_FFT (h : K (tri F (tri F F T) F) (tri T (tri F F T) T)) :
    K F T :=
  pullB (tri (tri B B B) B B) (tri B (tri B B B) (tri B B B)) _ _ (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest F (tri (tri B B B) B B) B (tri B B B) (tri B B B))) (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F (tri (tri (tri B B B) B B) B (tri B B B)) B B B))) (Base6.trans
  meet nest pullF (carry _ _ F B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
  pullB meet nest B B (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B (tri B B B) (nest B B B
  B B)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B (tri B B B) B) B B B B))))
  (Base6.trans meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eFTB eBTF
  eTBF eFBT eTFB eBFT meet nest T) (tri B (tri B B B) B)) (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B (tri B B B) B) T T T
  T) (Base6.glue_of carry pullF pullB meet nest B (tri B B B) B T (tri T T T))) (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest B (tri B B B) (Base6.exch_of carry pullF pullB meet nest eBTF T))
  (Base6.symm meet nest pullF (nest B B B B (tri T T (tri T F T))))))))) (Base6.trans meet nest pullF (nest (tri B B
  B) B (tri T T (tri T F T)) T T) (Base6.trans meet nest pullF (carry _ _ (tri B B B) T (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ B T (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest T T T F T))) (Base6.symm meet nest pullF (nest B T (tri T T F) T T))) (Base6.trans meet
  nest pullF (MetaClose.k1 carry pullF pullB meet nest T T (Base6.exch_of carry pullF pullB meet nest eBTF F))
  (Base6.glue_of carry pullF pullB meet nest T T (tri T F F) T T))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (nest T F F T T) (Base6.symm
  meet nest pullF h))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F (tri F F T) F)))
  (Base6.trans meet nest pullF (carry _ _ T F (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  eTFB T) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B T)))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest T F (tri F F B) T F)) (MetaClose.k1 carry pullF pullB meet nest T F
  (Base6.exch_of carry pullF pullB meet nest eTFB B))))))) (nest B B B (tri (tri F F (tri F B B)) T F) T)))))
  (Base6.symm meet nest pullF (nest F B (tri B B (tri (tri F F (tri F B B)) T F)) T B)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T B (Base6.trans meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eFBT (tri (tri F F (tri F B B)) T F)) (MetaClose.k3 carry pullF pullB
  meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest B T (tri F F (tri F B B)) T F)) (Base6.trans meet nest pullF (carry _ _ B F (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest F F F B B))) (Base6.symm meet nest pullF (nest T F (tri F F B) B T))) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest B T (Base6.exch_of carry pullF pullB meet nest eTFB B)) (Base6.trans meet
  nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F B B) B T) (MetaClose.k3 carry pullF pullB meet nest
  F F (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT F))))))) (Base6.symm meet nest
  pullF (nest B F F (tri (tri F F B) B B) F)))) (Base6.trans meet nest pullF (carry _ _ (tri B F F) F (nest F F B B
  B)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B F F) F (tri F B B) B F) (MetaClose.k3
  carry pullF pullB meet nest (tri B F F) F (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest
  eTBF F))))))))) (nest B B (tri (tri B F F) F (tri (tri F T B) B B)) T B)) (Base6.trans meet nest pullF (carry _ _ B
  B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B (tri B F F) F (tri
  (tri F T B) B B) T)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri B (tri B F F) F) (tri F T
  B) B B T)) (MetaClose.k1 carry pullF pullB meet nest B T (Base6.symm meet nest pullF (nest (tri B (tri B F F) F) F T
  B B))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest
  eFBT (tri (tri B (tri B F F) F) F T))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B B
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F B (Base6.trans
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest B (tri B F F) F F T) (Base6.symm meet nest pullF (nest B
  B F F (tri F F T))))) (nest (tri B B F) F (tri F F T) F B)) (Base6.trans meet nest pullF (carry _ _ (tri B B F) B h)
  (Base6.symm meet nest pullF (nest (tri B B F) T (tri F F T) T B))))) (Spine.Six.flip4FB carry pullF pullB meet nest
  eTBF (tri (tri B B F) T (tri F F T))))))) (Base6.symm meet nest pullF (nest B (tri (tri (tri B B F) T (tri F F T)) B
  B) B F B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1
  carry pullF pullB meet nest F B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest B (tri (tri B B F) T (tri F F T)) B B B)) (MetaClose.k1 carry pullF pullB
  meet nest B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B (tri B B F) T (tri F F T) B))
  (Base6.symm meet nest pullF (nest (tri B (tri B B F) T) F F T B))))) (Base6.trans meet nest pullF (Spine.Six.flip4FB
  carry pullF pullB meet nest eTBF (tri (tri B (tri B B F) T) F F)) (MetaClose.k1 carry pullF pullB meet nest B F
  (nest (tri B (tri B B F) T) F F B B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri B (tri
  B B F) T) (tri F F B) B B F) (carry _ _ (tri B (tri B B F) T) F (Spine.Six.flip4FB carry pullF pullB meet nest eFBT
  F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri B (tri B B F) T) (tri F B B) B T F))
  (MetaClose.k1 carry pullF pullB meet nest T F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (nest (tri B (tri B B F) T) F B B B)) (Spine.Six.flip4FB carry pullF
  pullB meet nest eFBT (tri B (tri B B F) T))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest
  (tri B (tri B B F) T) B B B T) (Base6.glue_of carry pullF pullB meet nest B (tri B B F) T B (tri B B T))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B (tri B B F)
  (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF T) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B B F T)))) (Base6.symm meet nest pullF (nest B B B F (tri B (tri B B F)
  T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B B B) F
  B (tri B B F) T)) (carry _ _ (tri B B B) T (Base6.exch_of carry pullF pullB meet nest eFBT F)))))))))) (nest (tri
  (tri B B B) (tri B B (tri B T F)) T) T F F B)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet
  nest (tri B B B) (tri B B (tri B T F)) T (tri T F F) B) (Base6.n23 carry pullF pullB meet nest (tri B B B) B B (tri
  B T F) (tri T (tri T F F) B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest B B B B (tri B (tri B T F) (tri T (tri T F F) B))) (MetaClose.k3 carry pullF pullB meet nest B B
  (MetaClose.k3 carry pullF pullB meet nest B B (Base6.n23 carry pullF pullB meet nest B B T F (tri T (tri T F F)
  B))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB
  eBTF eFTB meet nest (tri T F (tri T (tri T F F) B)))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
  meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F
  F (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F T F (tri T (tri T F F) B))))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F F T) F (tri T (tri T F F) B))))
  (Base6.trans meet nest pullF (carry _ _ F (tri T (tri T F F) B) h) (Base6.trans meet nest pullF (Base6.n23 carry
  pullF pullB meet nest F T (tri F F T) T (tri T (tri T F F) B)) (MetaClose.k3 carry pullF pullB meet nest F T
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F F T) T T (tri
  T F F) B)) (carry _ _ (tri F F T) B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF
  F))))))))) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT (tri (tri F F T) (tri B T
  (tri T T F)) B)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B F (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest (tri F F T) B T (tri T T F) B) (nest F F T B (tri T (tri T T F) B)))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F T B) (tri T (tri T T F) B))) (carry
  _ _ F (tri T (tri T T F) B) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest eBFT B)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest B F F F B)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB B)))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F (tri (tri B T F) F F) T (tri T T F) B)) (carry _ _ F B (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B T F) F F T (tri T T F)) (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest (tri B T F) F (Base6.exch_of carry pullF pullB meet nest eFTB F)) (nest B
  T F F (tri T T (tri T B F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B (tri T F F) T T (tri T B F))) (carry _ _ B (tri T B F) (Base6.trans meet
  nest pullF (nest T F F T T) (Base6.symm meet nest pullF h)))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (nest B F (tri F F T) F (tri T B F))) (MetaClose.k1 carry pullF pullB meet nest F (tri T B F) (Base6.exch_of
  carry pullF pullB meet nest eBFT T))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri
  F F (tri F T T)) F (tri T B F) B) (Base6.n23 carry pullF pullB meet nest F F F (tri F T T) (tri F (tri T B F)
  B)))))) (Base6.exch_of carry pullF pullB meet nest eBFT (tri F (tri F T T) (tri F (tri T B F) B)))) (Base6.trans
  meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (MetaClose.k3 carry pullF pullB meet nest F T (Base6.symm meet nest pullF (nest F F T T (tri F (tri T B F)
  B)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T (tri F F T) T (tri F (tri T B F) B))))
  (Base6.trans meet nest pullF (carry _ _ F (tri F (tri T B F) B) (Base6.symm meet nest pullF h)) (Base6.trans meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F F T) F (tri F (tri T B F) B)) (MetaClose.k3 carry pullF
  pullB meet nest F F (Base6.glue_of carry pullF pullB meet nest F F T F (tri F (tri T B F) B))))))) (Base6.symm meet
  nest pullF (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri T F (tri F (tri T B F) B))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans
  meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest T T (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T F (Base6.symm meet nest
  pullF (nest F T B F B))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F (tri F T B) F B))))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri F (tri F T B) F) B)))) (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri T T (tri F (tri F T B) F)) B)))) (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri T T (tri T T (tri F (tri F T B) F))) B))) (Base6.trans
  meet nest pullF (carry _ _ T B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (ThmEN.lapF carry pullF
  pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri F (tri F T B) F)) (MetaClose.k3 carry pullF pullB meet nest F F
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F
  (MetaClose.k3 carry pullF pullB meet nest F F (Base6.n23 carry pullF pullB meet nest F F T B F))) (Base6.symm meet
  nest pullF (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri T B F)))) (Base6.trans meet
  nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T B F))) (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri T T B) F)))) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri T T (tri T T B)) F)) (carry _ _ T F (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest
  B) (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest F F F F B)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF
  pullB meet nest eTFB F))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest F F (tri F T F) F F)) (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T F)) h)))))))))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F T (tri (tri T (tri F F T) T) F F)
  F)) (Base6.trans meet nest pullF (carry _ _ (tri F F T) F (Base6.glue_of carry pullF pullB meet nest T (tri F F T) T
  F F)) (Base6.n23 carry pullF pullB meet nest (tri F F T) T (tri F F T) (tri T F F) F))))) (Base6.symm meet nest
  pullF (nest T (tri F F T) T (tri (tri F F T) (tri T F F) F) B))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri (tri F F T) (tri T F F) F) B
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF h) (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F F F T F) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT F))))) (nest
  B F (tri F F F) (tri (tri F F T) (tri T F F) F) B)) (Base6.trans meet nest pullF (carry _ _ B B (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F
  (tri (tri F F T) (tri T F F) F)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F
  (MetaClose.k3 carry pullF pullB meet nest F F (Base6.glue_of carry pullF pullB meet nest F F T (tri T F F) F)))
  (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri T (tri T F F)
  F))))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (MetaClose.k3 carry pullF pullB meet nest
  T T (Base6.n23 carry pullF pullB meet nest T T F F F))) (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (tri F F F))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.symm meet
  nest pullF (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest F))) (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest F F T T (tri T T (tri T T F))))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri F F T) T (tri T T (tri T T F)))) (carry
  _ _ T (tri T T (tri T T F)) (Base6.symm meet nest pullF h))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest T F (tri F F T) F (tri T T (tri T T F)))) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest F (tri T T (tri T T F)) (Base6.exch_of carry pullF pullB meet nest eTFB
  T)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F F (tri F B T)) F T T (tri T T
  F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest (tri (tri F F (tri F B T)) F T) T T T F)) (MetaClose.k1 carry pullF pullB meet nest T F
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFTB (tri F
  F (tri F B T))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T B (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri
  F B T) T T) (MetaClose.k3 carry pullF pullB meet nest F F (Spine.Six.flip4FB carry pullF pullB meet nest eBTF F)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F T T)
  T F)) (MetaClose.k1 carry pullF pullB meet nest T F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
  meet nest eBFT T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest B F (tri F F T) T F) (carry _
  _ B F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T T) (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eBFT T))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB
  meet nest B B F (tri F F T) F) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B h)
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B T (tri F F T) T))))))) (nest (tri B B T)
  (tri F F T) T T B))) (Base6.trans meet nest pullF (carry _ _ (tri B B T) B (Base6.trans meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eFTB F) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest F T T T B) (Base6.exch_of carry pullF pullB meet nest eFTB B)))) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (nest (tri B B T) T T (tri T B B) B)) (MetaClose.k1 carry pullF pullB meet nest (tri T B B) B
  (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBTF B) (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest B T T T F) (Base6.exch_of carry pullF pullB meet nest eBTF F)))))))))
  (Base6.trans meet nest pullF (nest (tri T T (tri T F F)) (tri T B B) B T F) (nest T T (tri T F F) (tri (tri T B B) B
  T) F)))))) (Base6.symm meet nest pullF (nest B T (tri T (tri T F F) (tri (tri T B B) B T)) F B)))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F B (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B T (Base6.n23 carry pullF pullB meet nest T
  T F F (tri (tri T B B) B T))) (Base6.exch_of carry pullF pullB meet nest eBTF (tri F F (tri (tri T B B) B T))))
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest T F (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest
  F F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT T))
  (nest T F B B B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
  nest F F T (tri F B B) B)) (Base6.n23 carry pullF pullB meet nest (tri F F T) F B B B)))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F (tri F F T) F (tri B B B))) (carry _ _
  T (tri B B B) h)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  T T T (tri T (tri F F T) T) (tri B B B))) (carry _ _ T (tri B B B) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.symm meet nest pullF (nest T F F T T))) (Base6.symm
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T F F) T T))) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  eBTF F))) (Base6.trans meet nest pullF (nest B T (tri T T F) T T) (carry _ _ B T (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T T F T) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest eBTF T)))))))))))) (nest T (tri B (tri B T (tri T T T)) T) (tri B B B) F B)) (Base6.trans meet nest pullF
  (carry _ _ T B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri B (tri B T (tri T T T)) T) B B B
  F)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF
  (tri B (tri B T (tri T T T)) T))) (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest B (tri B T (tri T T T)) T T B) (carry _ _ B B (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest T T (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest
  B T T T T))) (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF
  pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest T) B))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB
  meet nest B (tri (tri B B B) B B) B B B) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B (tri B B
  B) B B (tri B B B))) (MetaClose.k1 carry pullF pullB meet nest B (tri B B B) (Base6.symm meet nest pullF (nest B B B
  B B)))))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri (tri (tri B B B) B B) B
  (tri B B B)) B B B) (Base6.n23 carry pullF pullB meet nest T (tri (tri B B B) B B) B (tri B B B) (tri B B B))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `T` on the two sides of `FBF` -/
theorem p13_FT_FBF (h : K (tri F (tri F B F) F) (tri T (tri F B F) T)) :
    K F T :=
  pullB (tri B (tri B B B) (tri B B B)) (tri B (tri B B B) (tri (tri B B B) B B)) _ _ (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F (tri B (tri B B B) (tri B B B)) B (tri B B B) (tri (tri B B B) B B))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri (tri B (tri B B B) (tri B B B)) B (tri B B
  B)) (tri B B B) B B)) (carry _ _ F B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (nest (tri (tri B (tri B B B) (tri B B B)) B (tri B B B)) B B B B))
  (MetaClose.k1 carry pullF pullB meet nest B B (MetaClose.k1 carry pullF pullB meet nest B B (Base6.symm meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest (tri B (tri B B B) (tri B B B)) B B B B))))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF
  eFBT eBFT eTFB eBTF eFTB meet nest T) (tri (tri B (tri B B B) (tri B B B)) B B))) (MetaClose.k1 carry pullF pullB
  meet nest F F (nest (tri (tri B (tri B B B) (tri B B B)) B B) F F F F)))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (nest (tri (tri B (tri B B B) (tri B B B)) B B) (tri F F F) F F F) (nest (tri B (tri B B B) (tri B B
  B)) B B (tri (tri F F F) F F) F)) (Base6.trans meet nest pullF (nest B (tri B B B) (tri B B B) (tri B B (tri (tri F
  F F) F F)) F) (carry _ _ B F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B B B) B B B
  (tri B B (tri (tri F F F) F F))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B B B
  (tri B B (tri B B (tri (tri F F F) F F)))) (MetaClose.k3 carry pullF pullB meet nest B B (Base6.symm meet nest pullF
  (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri (tri F F F) F F))))))))))))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (nest F B (tri B B (tri F F (tri F F (tri F F (tri (tri F F F) F F)))))
  F B)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F B (Base6.trans meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eFBT (tri F F (tri F F (tri F F (tri (tri F F F) F F))))) (MetaClose.k3
  carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F (tri F F (tri (tri F
  F F) F F))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T F
  (tri F F F) (tri F F (tri (tri F F F) F F)))) (carry _ _ B (tri F F (tri (tri F F F) F F)) (Base6.exch_of carry
  pullF pullB meet nest eTFB F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest B F F (tri F B F) (tri F F (tri (tri F F F) F F))) (MetaClose.k3 carry pullF pullB meet nest B F
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest F (tri F B F) F F (tri (tri F F F) F F))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
  pullB meet nest F (tri (tri F F F) F F) h) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest
  (tri T (tri F B F) T) F (tri F F F) F F)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F
  F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri F B F)
  T F (tri F F F)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T (tri F B F) (Base6.exch_of
  carry pullF pullB meet nest eTFB F)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri F B
  F) F F (tri F B F))))) (Base6.trans meet nest pullF (carry _ _ T (tri F B F) (Base6.trans meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eBFT F) (nest F F F F T))) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (nest T F (tri F F F) T (tri F B F))) (MetaClose.k1 carry pullF pullB meet nest T (tri F B F)
  (Base6.exch_of carry pullF pullB meet nest eTFB F)))))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest (tri F F (tri F B F)) T (tri F B F) F F) (Base6.glue_of carry pullF pullB meet nest F F (tri F B F)
  T (tri (tri F B F) F F))))))) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT (tri (tri
  F B F) T (tri (tri F B F) F F))) (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F T (tri F B F) T (tri (tri F B F) F F))) (Base6.trans meet nest pullF (carry _ _ F (tri (tri F B F) F F)
  (Base6.symm meet nest pullF h)) (Base6.symm meet nest pullF (nest F F (tri F B F) F (tri (tri F B F) F F)))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F F (tri F B
  F)) F (tri F B F) F F)) (Base6.trans meet nest pullF (carry _ _ (tri F F (tri F B F)) F h) (MetaClose.k1 carry pullF
  pullB meet nest (tri T (tri F B F) T) F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB
  F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T F (tri F F F) (tri T (tri F B F) T) F)
  (Base6.trans meet nest pullF (carry _ _ T F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (nest F F F F (tri T (tri F B F) T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri F F F) F T (tri F B F) T)) (MetaClose.k1 carry pullF pullB meet nest
  (tri F B F) T (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT F))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (nest (tri F B F) F F (tri F B F) T) (carry _ _ (tri F B F) T
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB F)))) (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest (tri F B F) T F (tri F F F) T) (MetaClose.k3 carry pullF pullB meet nest (tri
  F B F) T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F F F T)) (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eBFT F)))))))) (Base6.symm meet nest pullF (nest T (tri F B F) T (tri
  (tri F B F) F F) F)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri (tri F B F) F F)
  F (Base6.symm meet nest pullF h)) (Base6.trans meet nest pullF (nest F (tri F B F) F (tri (tri F B F) F F) F) (carry
  _ _ F F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F B F)
  F (tri F B F) F F)) (carry _ _ (tri F B F) F h)))))))))))))) (nest B B (tri F F (tri F (tri (tri F B F) (tri T (tri
  F B F) T) F) F)) F B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ B B (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F (tri F (tri (tri F B F) (tri T
  (tri F B F) T) F) F) F) (MetaClose.k3 carry pullF pullB meet nest B F (Base6.trans meet nest pullF (Base6.n23 carry
  pullF pullB meet nest F F (tri (tri F B F) (tri T (tri F B F) T) F) F F) (MetaClose.k3 carry pullF pullB meet nest F
  F (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.symm meet nest pullF (nest (tri
  F B F) T (tri F B F) T F))) (Spine.Six.flip4FB carry pullF pullB meet nest eTFB (tri (tri F B F) T (tri F B
  F)))))))) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT (tri (tri (tri (tri F B F) T
  (tri F B F)) F F) F B)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T (tri
  (tri (tri F B F) T (tri F B F)) F F) F B)) (Base6.trans meet nest pullF (carry _ _ F B (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest T (tri (tri F B F) T (tri F B F)) F F F)) (MetaClose.k1 carry pullF pullB meet
  nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T (tri F B F) T
  (tri F B F) F)) (MetaClose.k1 carry pullF pullB meet nest (tri F B F) F (Base6.symm meet nest pullF h)))
  (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F (tri F B F) F (tri F B F) F) (MetaClose.k3
  carry pullF pullB meet nest F (tri F B F) h)))))) (Base6.symm meet nest pullF (nest F (tri F (tri F B F) (tri T (tri
  F B F) T)) F F B)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F B (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F (tri F B
  F) (tri T (tri F B F) T) F)) (MetaClose.k1 carry pullF pullB meet nest (tri T (tri F B F) T) F (Base6.symm meet nest
  pullF (Base6.exch_of carry pullF pullB meet nest eTFB F)))) (Base6.trans meet nest pullF (nest T F (tri F F F) (tri
  T (tri F B F) T) F) (carry _ _ T F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (nest F F F F (tri T (tri F B F) T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of
  carry pullF pullB meet nest (tri F F F) F T (tri F B F) T)) (MetaClose.k1 carry pullF pullB meet nest (tri F B F) T
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT F))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest (tri F B F) F F (tri F B F) T) (carry _ _ (tri F B F) T (Base6.symm meet nest
  pullF (Base6.exch_of carry pullF pullB meet nest eTFB F)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest (tri F B F) T F (tri F F F) T) (MetaClose.k3 carry pullF pullB meet nest (tri F B F) T (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (nest F F F F T)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry
  pullF pullB meet nest eBFT F)))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest T (tri F B F) T (tri (tri F B F) F F) F)) (MetaClose.k1 carry pullF pullB meet nest (tri (tri F B
  F) F F) F (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF (nest F (tri F B F) F (tri (tri F B F) F F)
  F) (carry _ _ F F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  (tri F B F) F (tri F B F) F F)) (carry _ _ (tri F B F) F h))))))) (Base6.trans meet nest pullF (nest F (tri (tri F B
  F) (tri T (tri F B F) T) F) F F B) (carry _ _ F B (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
  nest F F (Base6.symm meet nest pullF (nest (tri F B F) T (tri F B F) T F))) (Spine.Six.flip4FB carry pullF pullB
  meet nest eTFB (tri (tri F B F) T (tri F B F))))))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest F F F (tri (tri (tri (tri F B F) T (tri F B F)) F F) F B) B)))))) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest B F (tri F F (tri (tri (tri (tri F B F) T (tri F B F)) F F) F B)) B B)) (MetaClose.k1 carry pullF
  pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eBFT (tri (tri (tri (tri F B F) T (tri F B F)) F F) F B)) (MetaClose.k3
  carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest F T (tri (tri (tri F B F) T (tri F B F)) F F) F B)) (carry _ _ F B
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T (tri (tri F B F) T (tri F B F)) F F F))
  (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (nest T (tri F B F) T (tri F B F) F)) (MetaClose.k1 carry pullF pullB meet nest (tri F B F) F
  (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F (tri F B
  F) F (tri F B F) F) (MetaClose.k3 carry pullF pullB meet nest F (tri F B F) h))))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest F (tri F (tri F B F) (tri T (tri F B F) T)) F F B)) (MetaClose.k1 carry pullF
  pullB meet nest F B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest F F (tri F B F) (tri T (tri F B F) T) F)) (MetaClose.k1 carry pullF pullB meet
  nest (tri T (tri F B F) T) F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB F))))
  (Base6.trans meet nest pullF (nest T F (tri F F F) (tri T (tri F B F) T) F) (carry _ _ T F (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F F F (tri T (tri F B F) T))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F F F) F T (tri F B F)
  T)) (MetaClose.k1 carry pullF pullB meet nest (tri F B F) T (Base6.symm meet nest pullF (Spine.Six.flip4FB carry
  pullF pullB meet nest eBFT F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri F B F) F F
  (tri F B F) T) (carry _ _ (tri F B F) T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB
  F)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F B F) T F (tri F F F) T)
  (MetaClose.k3 carry pullF pullB meet nest (tri F B F) T (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest F F F F T)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT F))))))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T (tri F B F) T (tri
  (tri F B F) F F) F)) (MetaClose.k1 carry pullF pullB meet nest (tri (tri F B F) F F) F (Base6.symm meet nest pullF
  h))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F (tri F B F) F (tri (tri F B F) F F)
  F) (MetaClose.k3 carry pullF pullB meet nest F (tri F B F) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest F (tri F B F) F F F)) (MetaClose.k1 carry pullF pullB meet nest F F h))))))))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F (tri F B F) (tri (tri T (tri F B F) T)
  F F)) F B)) (Base6.trans meet nest pullF (carry _ _ F B (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest F F (tri F B F) (tri (tri T (tri F B F) T) F F) F)) (MetaClose.k1 carry pullF
  pullB meet nest (tri (tri T (tri F B F) T) F F) F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest eTFB F)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T F (tri F F F)) (tri T
  (tri F B F) T) F F F) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri T F (tri F F F)) T (tri F
  B F) T (tri F F F))) (MetaClose.k1 carry pullF pullB meet nest T (tri F F F) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest T F (tri F F F) T (tri F B F)) (Base6.trans meet nest pullF (carry _ _ T (tri F B
  F) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F F F T)) (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eBFT F)))) (Base6.n23 carry pullF pullB meet nest T (tri F B F) F F
  (tri F B F)))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T (tri F B F) (Base6.symm meet
  nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB F))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest T (tri F B F) T F (tri F F F))) (MetaClose.k1 carry pullF pullB
  meet nest F (tri F F F) (Base6.symm meet nest pullF h)))))))))) (Base6.symm meet nest pullF (nest F (tri (tri F (tri
  F B F) F) F (tri F F F)) T (tri F F F) B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest (tri F F F) B (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest F (tri F (tri F B F) F) F (tri F F F) T)) (MetaClose.k1 carry pullF pullB meet nest (tri F F F) T (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (nest F F (tri F B F) F F)) (MetaClose.k1 carry pullF pullB meet nest F
  F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB F))))))) (Base6.trans meet nest pullF
  (nest (tri (tri T F (tri F F F)) F F) (tri F F F) T (tri F F F) B) (nest (tri T F (tri F F F)) F F (tri (tri F F F)
  T (tri F F F)) B))) (Base6.trans meet nest pullF (nest T F (tri F F F) (tri F F (tri (tri F F F) T (tri F F F))) B)
  (Base6.trans meet nest pullF (carry _ _ T B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F (tri F F (tri (tri F F F) T (tri F F F))))
  (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri (tri F F F) T (tri F F F)))) (Base6.trans
  meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (MetaClose.k3 carry pullF pullB meet nest B B
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B (tri F F F) T
  (tri F F F))) (carry _ _ B (tri F F F) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B F F F T))
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B))))))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B B B (tri B (tri (tri B B F) F F) (tri F F F)))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B (tri B B
  B) B (tri (tri B B F) F F) (tri F F F))) (Base6.symm meet nest pullF (nest (tri B (tri B B B) B) (tri B B F) F F
  (tri F F F)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest
  (tri (tri B (tri B B B) B) (tri B B F) F) F F F F)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB
  meet nest F F (MetaClose.k1 carry pullF pullB meet nest F F (Base6.symm meet nest pullF (nest (tri B (tri B B B) B)
  B B F F)))) (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF
  eFTB meet nest T) (tri (tri B (tri B B B) B) B B))))))) (Base6.n23 carry pullF pullB meet nest T (tri (tri (tri (tri
  B (tri B B B) B) B B) B B) B B) B B B)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest T (tri (tri (tri (tri B (tri B B B) B) B B) B B) B B) (tri B B B) B B)
  (carry _ _ T (tri (tri B B B) B B) (Base6.glue_of carry pullF pullB meet nest (tri (tri B (tri B B B) B) B B) B B B
  B))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri (tri B (tri B B B) B) B B) B (tri B
  B B) (tri (tri B B B) B B)) (carry _ _ T (tri B (tri B B B) (tri (tri B B B) B B)) (Base6.glue_of carry pullF pullB
  meet nest B (tri B B B) B B B))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `T` on the two sides of `FBB` -/
theorem p13_FT_FBB (h : K (tri F (tri F B B) F) (tri T (tri F B B) T)) :
    K F T :=
  pullB (tri B (tri B B B) (tri B B B)) (tri B (tri B B B) (tri (tri B B B) B B)) _ _ (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F (tri B (tri B B B) (tri B B B)) B (tri B B
  B) (tri (tri B B B) B B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri F (tri B (tri B B B)
  (tri B B B)) B) B B B (tri (tri B B B) B B))) (MetaClose.k3 carry pullF pullB meet nest (tri (tri F (tri B (tri B B
  B) (tri B B B)) B) B B) B (nest B B B B B)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri (tri F (tri B (tri B B B) (tri B B B)) B) B B) B B (tri B B B) B))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri B B B) B (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest B B (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest F B (tri B B B) (tri B B B) B)) (Base6.symm meet nest pullF (nest (tri F B
  (tri B B B)) B B B B))))) (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF
  carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest T) (tri (tri F B (tri B B B)) B B))))) (Base6.n23 carry
  pullF pullB meet nest (tri (tri (tri (tri (tri F B (tri B B B)) B B) F F) F F) F F) B B B B)))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri (tri (tri F B (tri B B
  B)) B B) F F) F F) F F B (tri B B B)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri
  (tri (tri (tri F B (tri B B B)) B B) F F) F F) F (Base6.exch_of carry pullF pullB meet nest eFBT B)) (Base6.symm
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri (tri (tri F B (tri B B B)) B B) F F) F F) F B B
  (tri B T B))))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B (tri B T B) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eTFB (tri (tri (tri F B (tri B B B)) B B) F F))) (MetaClose.k1 carry
  pullF pullB meet nest F F (Base6.glue_of carry pullF pullB meet nest (tri (tri F B (tri B B B)) B B) F F T F)))
  (Base6.trans meet nest pullF (nest (tri (tri F B (tri B B B)) B B) F (tri F T F) F F) (nest (tri F B (tri B B B)) B
  B (tri F (tri F T F) F) F))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F B (tri B B B) (tri B
  B (tri F (tri F T F) F)) F) (carry _ _ F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23
  carry pullF pullB meet nest B B B B (tri B B (tri F (tri F T F) F))) (Base6.symm meet nest pullF (ThmEN.lapF carry
  pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri F (tri F T F) F)))) (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest
  F F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F T
  F) F)) (Base6.trans meet nest pullF (carry _ _ F F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest eBFT F))) (Base6.n23 carry pullF pullB meet nest F B F (tri F F F) F)))) (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eTFB (tri F (tri F F F) F))))) (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F F T F (tri F F (tri F (tri F F F) F)))))))) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (nest F F (tri F T F) (tri F F (tri F (tri F F F) F)) F)) (MetaClose.k1 carry pullF pullB meet nest
  (tri F F (tri F (tri F F F) F)) F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT
  F))))))) (Base6.trans meet nest pullF (nest (tri B F (tri F F F)) (tri F F (tri F (tri F F F) F)) F B (tri B T B))
  (Base6.glue_of carry pullF pullB meet nest B F (tri F F F) (tri (tri F F (tri F (tri F F F) F)) F B) (tri B T
  B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry
  pullF pullB meet nest B F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest F F F (tri (tri F F (tri F (tri F F F) F)) F B) (tri B T B)) (carry _ _ F (tri B
  T B) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest F F (tri F (tri F F F) F) F B) (MetaClose.k3 carry pullF pullB meet nest
  F F (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F B (Base6.n23 carry pullF pullB meet
  nest F F F F F)) (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F B))))) (Base6.trans meet nest pullF
  (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri (tri F F F) F B)) (MetaClose.k3 carry
  pullF pullB meet nest B B (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (MetaClose.k3
  carry pullF pullB meet nest B B (nest F F F F B)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B F (tri F F F) B)) (carry _ _ B B (Base6.exch_of carry pullF pullB meet
  nest eBFT F)))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F B B (tri B B (tri B (tri F F
  (tri F T F)) B)) (tri B T B))) (Base6.symm meet nest pullF (nest (tri F B B) B B (tri B (tri F F (tri F T F)) B)
  (tri B T B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ (tri (tri F B B) B B) (tri B T
  B) (Base6.symm meet nest pullF (nest B F F (tri F T F) B))) (Base6.n23 carry pullF pullB meet nest (tri (tri F B B)
  B B) (tri B F F) (tri F T F) B (tri B T B))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest
  (tri (tri F B B) B B) (tri B F F) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F T F B (tri B T
  B)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri T F B) B
  T B)) (carry _ _ F B (Base6.trans meet nest pullF (nest T F B B T) (Base6.symm meet nest pullF h))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F (tri F B B) F B)) (MetaClose.k1
  carry pullF pullB meet nest F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB B))))
  (Base6.trans meet nest pullF (nest T F (tri F F B) F B) (carry _ _ T B (Base6.trans meet nest pullF (Base6.n23 carry
  pullF pullB meet nest F F F B F) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB
  F)))))))) (nest (tri F B B) B B (tri B F F) (tri T (tri T F (tri F F F)) B))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ (tri F B B) (tri T (tri T F (tri F F F)) B)
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest eTBF F)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T B B B F)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF T))
  (nest T T B B B)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F B B) (tri T (tri T B
  B) B) T (tri T F (tri F F F)) B))) (Base6.trans meet nest pullF (carry _ _ (tri F B B) B (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (nest T (tri T B B) B T (tri T F (tri F F F))) (carry _ _ T (tri T F (tri F F F))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT T))
  (nest T F B B B)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri F B B) B (tri T F
  (tri F F F))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest (tri F B B) B T F (tri F F F))) (MetaClose.k1 carry pullF pullB meet nest F (tri F F F)
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT F)))) (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri F F B) B B F (tri F F F)) (MetaClose.k3 carry pullF pullB meet nest
  (tri F F B) B (Base6.exch_of carry pullF pullB meet nest eBFT F)))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (nest F F B B (tri F F (tri F T F))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
  nest F (tri F B B) F F (tri F T F)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F (tri
  F T F) (Base6.trans meet nest pullF h (Base6.n23 carry pullF pullB meet nest T F B B T))) (Base6.glue_of carry pullF
  pullB meet nest T F (tri B B T) F (tri F T F)))))) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest eBTF (tri (tri B B T) F (tri F T F)))))))) (nest F B B (tri B T (tri T T (tri (tri B B T) F (tri F T F)))) B)))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ F B (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  eFBT (tri T T (tri (tri B B T) F (tri F T F))))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet
  nest F B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B T T (tri (tri B B T) F (tri F T
  F))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B (tri B T T) (tri (tri B B T) F (tri
  F T F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ F (tri (tri B B T) F (tri F T F))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT T))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F B B B T))
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT F))))) (MetaClose.k3 carry pullF
  pullB meet nest F (tri (tri F F B) B B) (nest B B T F (tri F T F)))) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest F (tri F F B) B B (tri B (tri B T F) (tri F T F)))) (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest (tri F (tri F F B) B) B B (tri B T F) (tri F T F)))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ (tri F (tri F F B) B) (tri F T F) (Base6.symm meet nest pullF (Base6.exch_of
  carry pullF pullB meet nest eFBT F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri F (tri F F
  B) B) F B (tri B B F) (tri F T F))) (MetaClose.k1 carry pullF pullB meet nest (tri B B F) (tri F T F) (Base6.trans
  meet nest pullF (nest F (tri F F B) B F B) (carry _ _ F B (Base6.trans meet nest pullF (nest F F B B F) h))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri F (tri T (tri F B
  B) T) B) B B F (tri F T F))) (MetaClose.k1 carry pullF pullB meet nest F (tri F T F) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest B B (Base6.symm meet nest pullF (nest F T (tri F B B) T B)))
  (Spine.Six.flip4FB carry pullF pullB meet nest eTBF (tri F T (tri F B B)))))) (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri (tri F T (tri F B B)) B B) B F F (tri F T F)) (MetaClose.k3 carry
  pullF pullB meet nest (tri (tri F T (tri F B B)) B B) B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
  meet nest eBFT F)))))))) (Base6.n23 carry pullF pullB meet nest F (tri (tri F T (tri F B B)) B B) B (tri B F (tri F
  F F)) B)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri F T (tri F B B)) B B (tri B
  (tri B F (tri F F F)) B)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T (tri F B B) (tri
  B B (tri B (tri B F (tri F F F)) B))) (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F B B (tri B B (tri B (tri B F (tri F F F))
  B))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T F (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (MetaClose.k3 carry pullF pullB meet nest
  B B (Base6.n23 carry pullF pullB meet nest B B F (tri F F F) B))) (Base6.symm meet nest pullF (ThmEN.lapF carry
  pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri F (tri F F F) B)))) (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest
  F F (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.symm meet nest pullF (nest F F
  F F B))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F F F) F B)))) (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F (tri F F F) F) B)))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F (tri F F F) F)) B))))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T F F (tri F F (tri F F (tri F (tri F F F) F))) B)))) (Base6.trans meet nest
  pullF (carry _ _ T B (Base6.trans meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet
  nest (tri F (tri F F F) F)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (MetaClose.k3
  carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest B B F (tri F F F) F)) (carry _ _ B F (Base6.exch_of carry pullF pullB meet nest eBFT F)))))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B B (tri B (tri F F (tri F T F)) F))))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T B (tri B B B) (tri B (tri F F (tri F T F)) F) B))
  (MetaClose.k1 carry pullF pullB meet nest (tri B (tri F F (tri F T F)) F) B (Base6.exch_of carry pullF pullB meet
  nest eTBF B)))))))))))) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT (tri (tri B B
  (tri B F B)) (tri B (tri F F (tri F T F)) F) B)) (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet
  nest pullF (MetaClose.k3 carry pullF pullB meet nest F T (nest B B (tri B F B) (tri B (tri F F (tri F T F)) F) B))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T B (tri B (tri B
  F B) (tri B (tri F F (tri F T F)) F)) B)) (carry _ _ F B (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest T B (Base6.n23 carry pullF pullB meet nest B B F B (tri B (tri F F (tri F
  T F)) F))) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF (tri F B (tri B (tri F F
  (tri F T F)) F))) (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (MetaClose.k3 carry pullF pullB meet nest B F (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest F B B (tri F F (tri F T F)) F)) (Base6.n23 carry pullF pullB meet nest
  (tri F B B) F F (tri F T F) F))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F (tri F B B)
  F (tri F (tri F T F) F)))) (Base6.trans meet nest pullF (carry _ _ B (tri F (tri F T F) F) h) (Base6.n23 carry pullF
  pullB meet nest B T (tri F B B) T (tri F (tri F T F) F))))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT (tri (tri F B B) T (tri F (tri F T
  F) F)))) (MetaClose.k3 carry pullF pullB meet nest F B (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
  meet nest B B (Base6.glue_of carry pullF pullB meet nest F B B T (tri F (tri F T F) F))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B F B (tri B T (tri F (tri F T F) F))))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B (tri B F B) (tri B T (tri F (tri F T F)
  F)))) (carry _ _ F (tri B T (tri F (tri F T F) F)) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest eTBF B)))))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest F F F (tri F (tri T B (tri B B B)) (tri B T (tri F (tri F T F) F))) B)) (Base6.trans meet nest pullF (carry _ _
  F B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F
  (Base6.n23 carry pullF pullB meet nest F T B (tri B B B) (tri B T (tri F (tri F T F) F)))) (Base6.symm meet nest
  pullF (Base6.exch_of carry pullF pullB meet nest eBFT (tri B (tri B B B) (tri B T (tri F (tri F T F) F))))))
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B F (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest
  pullF (Base6.n23 carry pullF pullB meet nest B B B B (tri B T (tri F (tri F T F) F))) (MetaClose.k3 carry pullF
  pullB meet nest B B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT (tri F (tri F T F)
  F)))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B B (tri F B (tri B B (tri F (tri F T
  F) F)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F
  (tri F B B) F B (tri B B (tri F (tri F T F) F)))) (MetaClose.k1 carry pullF pullB meet nest B (tri B B (tri F (tri F
  T F) F)) h))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T
  (tri F B B) T B (tri B B (tri F (tri F T F) F))) (MetaClose.k3 carry pullF pullB meet nest T (tri F B B)
  (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF (tri F (tri F T F) F)) (MetaClose.k3
  carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest B F F (tri F T F) F)) (carry _ _ B F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
  meet nest eBFT F)))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F B B (tri B B (tri B
  (tri B F (tri F F F)) F))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T F (Base6.trans
  meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (MetaClose.k3 carry pullF pullB meet nest B B
  (Base6.n23 carry pullF pullB meet nest B B F (tri F F F) F))) (Base6.symm meet nest pullF (ThmEN.lapF carry pullF
  pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri F (tri F F F) F))))) (Base6.exch_of carry pullF pullB meet nest
  eTFB (tri F F (tri F F (tri F (tri F F F) F))))))))) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB
  meet nest eBFT (tri F B (tri F F (tri F F (tri F (tri F F F) F))))) (MetaClose.k3 carry pullF pullB meet nest F F
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F T (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest F B (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest F F (MetaClose.k3 carry pullF pullB meet nest F F (Base6.n23 carry pullF
  pullB meet nest F F F F F))) (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri F F F)))
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest B B F F F)) (Spine.Six.flip4FB carry pullF pullB meet nest eBFT
  B))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B (tri B F F) F T))) (Base6.trans meet
  nest pullF (carry _ _ B T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B B F F F))
  (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B))) (Base6.n23 carry pullF pullB meet nest B (tri B F F) F T
  T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B F
  F) (tri F T T))) (carry _ _ B (tri F T T) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  eTBF F))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F
  B B (tri T B (tri B B F)) (tri F T T))) (Base6.n23 carry pullF pullB meet nest (tri F B B) T B (tri B B F) (tri F T
  T))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T (tri F B
  B) T (tri B (tri B B F) (tri F T T)))) (carry _ _ F (tri B (tri B B F) (tri F T T)) (Base6.symm meet nest pullF
  h))))))))) (Base6.n23 carry pullF pullB meet nest F F F (tri F (tri F (tri F B B) F) (tri B (tri B B F) (tri F T
  T))) B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F (tri F B B) F) (tri B (tri B B F)
  (tri F T T)) B) (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest F (tri F B B) F (tri B (tri B B F) (tri F T T)) B) (Base6.n23 carry pullF pullB meet nest F F
  B B (tri F (tri B (tri B B F) (tri F T T)) B)))))) (Base6.trans meet nest pullF (ThmEN.lapF carry pullF pullB eTBF
  eFBT eBFT eTFB eBTF eFTB meet nest (tri B B (tri F (tri B (tri B B F) (tri F T T)) B))) (MetaClose.k3 carry pullF
  pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet
  nest B B (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F B
  (tri B B F) (tri F T T) B)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri F T T) B
  (Base6.exch_of carry pullF pullB meet nest eFBT F)) (nest B B (tri B T F) (tri F T T) B)))) (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B (tri B T F) (tri F T T)) B)))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B (tri B T F) (tri F T T))) B)))) (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B (tri B T F) (tri F T T)))) B)))
  (Base6.trans meet nest pullF (carry _ _ B B (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT
  eTFB eBTF eFTB meet nest (tri B (tri B T F) (tri F T T))))) (Base6.n23 carry pullF pullB meet nest B F F (tri F F
  (tri F F (tri B (tri B T F) (tri F T T)))) B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF (tri F (tri F F (tri F F (tri B (tri B T
  F) (tri F T T)))) B))) (MetaClose.k3 carry pullF pullB meet nest T B (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest B B F (tri F F (tri F F (tri B (tri B T F) (tri F T T)))) B)))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B B (tri B F (tri F F (tri F F (tri B (tri B T
  F) (tri F T T))))) B)) (carry _ _ T B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry
  pullF pullB meet nest eTBF (tri F F (tri F F (tri B (tri B T F) (tri F T T)))))) (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest T B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B F F (tri F F (tri B (tri
  B T F) (tri F T T))))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B B F) F F F (tri
  B (tri B T F) (tri F T T))))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F (tri B (tri B
  T F) (tri F T T)) (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B)) (Base6.glue_of carry pullF pullB meet nest
  (tri B F F) F T F (tri B (tri B T F) (tri F T T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest (tri B F F) F (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F B (tri B T F) (tri F T T))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (nest (tri T F B) B T F (tri F T T))) (MetaClose.k1 carry pullF pullB
  meet nest F (tri F T T) (Base6.trans meet nest pullF (nest T F B B T) (Base6.symm meet nest pullF h)))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest (tri F (tri F B B) F) F F T T)) (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet nest
  pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.n23 carry pullF pullB meet nest F F B B F)) (Base6.trans
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri B B F) F F) (MetaClose.k3 carry pullF pullB meet
  nest F F (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B)))))) (Base6.trans meet nest pullF (nest F F (tri
  (tri B F F) F T) T T) (carry _ _ F T (carry _ _ F T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest B F F F T) (Base6.exch_of carry pullF pullB meet nest eBFT T)))))))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest (tri B F F) F F (tri F (tri F F (tri F T T)) T) T))) (Base6.trans meet nest
  pullF (nest B F F (tri F F (tri F (tri F F (tri F T T)) T)) T) (Base6.trans meet nest pullF (carry _ _ B T
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (MetaClose.k3 carry pullF pullB meet nest
  F F (Base6.n23 carry pullF pullB meet nest F F F (tri F T T) T))) (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB
  eBTF eFTB meet nest (tri F (tri F T T) T)))) (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri F
  (tri F T T) T))) T)))))) (Base6.exch_of carry pullF pullB meet nest eTBF (tri B (tri B B (tri B B (tri F (tri F T T)
  T))) T)))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T B B (tri B F (tri B (tri B B (tri B B (tri F (tri F T T)
  T))) T)) B) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T B (Base6.n23 carry pullF pullB
  meet nest B B F (tri B (tri B B (tri B B (tri F (tri F T T) T))) T) B)) (Base6.exch_of carry pullF pullB meet nest
  eTBF (tri F (tri B (tri B B (tri B B (tri F (tri F T T) T))) T) B)))) (Base6.trans meet nest pullF (MetaClose.k3
  carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (MetaClose.k3 carry pullF pullB meet nest B F (Base6.trans meet nest pullF (carry _ _ F B (Base6.trans meet
  nest pullF (carry _ _ B T (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest F F T T T)) (Spine.Six.flip4FB carry pullF pullB meet nest eFTB F)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B (tri F T T) T
  B)) (carry _ _ B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B F T
  T T)) (Spine.Six.flip4FB carry pullF pullB meet nest eFTB B)) (Base6.trans meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest B T T T B) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF B)
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F B)))))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest B T (tri T T F) B B)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB
  meet nest B B (Base6.exch_of carry pullF pullB meet nest eBTF F)) (nest T T (tri T F F) B B))))) (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest B B T (tri T (tri T F F) B) B)))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest B B (tri B T (tri T (tri T F F) B)) B T)) (MetaClose.k1 carry pullF pullB meet
  nest B T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT (tri T (tri T F F) B)))))))
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri F B (tri B B (tri T (tri T F F) B))) B T
  B) (Base6.n23 carry pullF pullB meet nest F F B (tri B B (tri T (tri T F F) B)) (tri B T B))))) (Base6.exch_of carry
  pullF pullB meet nest eBFT (tri B (tri B B (tri T (tri T F F) B)) (tri B T B)))) (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F T B (tri B B (tri T (tri T F F) B)) (tri B T B))) (Base6.trans meet nest pullF (carry
  _ _ F (tri B T B) (Base6.exch_of carry pullF pullB meet nest eTBF (tri T (tri T F F) B))) (Base6.n23 carry pullF
  pullB meet nest F B B (tri B F (tri T (tri T F F) B)) (tri B T B))))) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB (tri B (tri B F (tri T (tri T F F) B)) (tri B T B))))
  (MetaClose.k3 carry pullF pullB meet nest T F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F B (tri B F (tri T (tri T
  F F) B)) (tri B T B))) (Base6.symm meet nest pullF (nest (tri F F B) B F (tri T (tri T F F) B) (tri B T B))))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri T (tri T F F) B) (tri B T B)
  (Base6.trans meet nest pullF (nest F F B B F) h)) (nest T (tri F B B) T (tri T (tri T F F) B) (tri B T B))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T (tri B T B) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F B B) T T (tri
  T F F) B)) (carry _ _ (tri F B B) B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF
  F)))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F B B (tri B T (tri T T F)) B)
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F B (Base6.n23 carry pullF pullB meet nest B
  B T (tri T T F) B)) (Base6.exch_of carry pullF pullB meet nest eFBT (tri T (tri T T F) B)))))) (Base6.n23 carry
  pullF pullB meet nest T B B (tri B T (tri T (tri T T F) B)) (tri B T B))) (Base6.trans meet nest pullF (MetaClose.k3
  carry pullF pullB meet nest T B (Base6.n23 carry pullF pullB meet nest B B T (tri T (tri T T F) B) (tri B T B)))
  (Base6.exch_of carry pullF pullB meet nest eTBF (tri T (tri T (tri T T F) B) (tri B T B)))))))))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F B
  B (tri B F (tri T (tri T (tri T T F) B) (tri B T B))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri T F B) B B F (tri T (tri T (tri T T F) B) (tri B T B))))
  (MetaClose.k1 carry pullF pullB meet nest F (tri T (tri T (tri T T F) B) (tri B T B)) (Spine.Six.flip4FB carry pullF
  pullB meet nest eFBT T)))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri (tri T B B) B
  T) F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest T T (tri T T F) B (tri B T B)) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (nest T T F B (tri B T B)) (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest T (tri T F B) B T B))) (Base6.trans meet nest pullF (carry _ _ T B (Base6.trans meet nest pullF
  (nest T F B B T) (Base6.symm meet nest pullF h))) (Base6.n23 carry pullF pullB meet nest T F (tri F B B) F B)))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF (tri (tri F
  B B) F B))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B T T T (tri (tri F B B) F B)))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri B T T) T
  (nest F B B F B)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B T T) T F (tri B B F)
  B))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri B B F) B (Base6.symm meet nest
  pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBTF B))) (nest (tri B B T) T T (tri B B F) B))))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri T B B) B T) F (tri
  B B T) (tri T T (tri B B F)) B)) (MetaClose.k1 carry pullF pullB meet nest (tri T T (tri B B F)) B (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest (tri (tri T B B) B T) F B B T)) (Base6.glue_of carry pullF pullB meet nest (tri T B B) B T
  (tri F B B) T)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri T B B) B (Base6.symm
  meet nest pullF h)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri T B B) B F (tri F B
  B) F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri F
  B B) F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF
  T)) (nest T T B B B))) (Base6.n23 carry pullF pullB meet nest (tri T (tri T B B) B) F B B F)) (Base6.trans meet nest
  pullF (nest T (tri T B B) B F (tri B B F)) (carry _ _ T (tri B B F) (Base6.symm meet nest pullF (Spine.Six.flip4FB
  carry pullF pullB meet nest eTBF T)))))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest B B (tri T (tri (tri T T B) B B) (tri B B F)) (tri T T (tri B B F)) B)) (carry _ _ B B
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ B (tri T T (tri B
  B F)) (Base6.n23 carry pullF pullB meet nest T (tri T T B) B B (tri B B F))) (Base6.symm meet nest pullF (nest B T
  (tri T T B) (tri B B (tri B B F)) (tri T T (tri B B F))))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
  pullB meet nest (tri B B (tri B B F)) (tri T T (tri B B F)) (Base6.exch_of carry pullF pullB meet nest eBTF B))
  (carry _ _ (tri T T (tri T F B)) (tri T T (tri B B F)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest B B B B F)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF
  pullB meet nest eTBF B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T T (tri T F B) (tri
  (tri B T B) B B) (tri T T (tri B B F))) (carry _ _ T (tri T T (tri B B F)) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri T F B) (tri B T B) B B)) (Base6.trans meet nest
  pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T (tri T F B) B T B)) (Base6.trans meet nest pullF (carry _ _ T B
  (Base6.trans meet nest pullF (nest T F B B T) (Base6.symm meet nest pullF h))) (Base6.symm meet nest pullF (nest T F
  (tri F B B) F B))))) (Spine.Six.flip4FB carry pullF pullB meet nest eFBT (tri T F (tri F B B))))))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri (tri (tri T F (tri F B B))
  B B) B T) T T (tri B B F))) (carry _ _ T (tri B B F) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eBTF (tri (tri T F (tri F B B)) B B)) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest T F (nest (tri T F (tri F B B)) B B T T)) (nest (tri T F (tri F B B)) (tri
  B B T) T T F))) (Base6.trans meet nest pullF (carry _ _ (tri T F (tri F B B)) F (Spine.Six.flip4FB carry pullF pullB
  meet nest eBTF B)) (Base6.trans meet nest pullF (nest T F (tri F B B) (tri (tri B T T) T F) F) (carry _ _ T F
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F (tri F B B) (tri B T T) T F)) (carry _ _ F F (Base6.trans meet nest pullF (nest F B B (tri B T T) T)
  (carry _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT T)))))) (Base6.trans meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F B (tri B B T)) T F) (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest F F (Base6.glue_of carry pullF pullB meet nest F B (tri B B T) T F))
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB (tri (tri B B T) T F))))))))))))))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B T (tri T (tri T F (tri
  F F (tri (tri B B T) T F))) F) (tri B B F) B)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
  nest (tri B B F) B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest B T (Base6.n23 carry pullF pullB meet nest T T F (tri F F (tri (tri B B T)
  T F)) F)) (Base6.exch_of carry pullF pullB meet nest eBTF (tri F (tri F F (tri (tri B B T) T F)) F))) (Base6.trans
  meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest T F (Base6.n23 carry pullF pullB meet nest F F F (tri (tri B B T) T F) F)) (Base6.trans meet nest
  pullF (Base6.exch_of carry pullF pullB meet nest eTFB (tri F (tri (tri B B T) T F) F)) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F F F B (tri F (tri (tri B B T) T F) F)))))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T F (tri F F B) (tri F (tri (tri B B T) T F) F))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (carry _ _ T (tri F (tri (tri B B T) T F) F) (Base6.exch_of carry pullF pullB
  meet nest eTFB B)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri F F (tri F B B)) F
  (tri (tri B B T) T F) F))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri (tri B B T) T
  F) F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F (tri F B B) F) (MetaClose.k3 carry
  pullF pullB meet nest T F h))) (Base6.symm meet nest pullF (nest (tri T F (tri T (tri F B B) T)) (tri B B T) T F
  F)))))) (nest (tri (tri T F (tri T (tri F B B) T)) (tri B B T) T) F F (tri B B F) B))) (Base6.trans meet nest pullF
  (carry _ _ (tri (tri T F (tri T (tri F B B) T)) (tri B B T) T) B (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest F F B B F)) h)) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (nest (tri (tri T F (tri T (tri F B B) T)) (tri B B T) T) T (tri F B B) T B)) (MetaClose.k1 carry pullF pullB
  meet nest T B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri T F (tri T (tri F B B) T)) (tri B
  B T) T T (tri F B B)) (Base6.trans meet nest pullF (carry _ _ (tri T F (tri T (tri F B B) T)) (tri F B B)
  (Spine.Six.flip4FB carry pullF pullB meet nest eBTF B)) (Base6.symm meet nest pullF (nest (tri T F (tri T (tri F B
  B) T)) (tri B T T) T F (tri F B B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry
  pullF pullB meet nest F (tri F B B) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri T F (tri T
  (tri F B B) T)) B T T T)) (Spine.Six.flip4FB carry pullF pullB meet nest eBTF (tri T F (tri T (tri F B B) T)))))
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri (tri T F (tri T (tri F B B) T)) T
  T) T F) F F B B))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest
  pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB (tri (tri T F (tri T (tri F B B) T)) T T)) (MetaClose.k1
  carry pullF pullB meet nest F B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
  pullB meet nest F F (nest T F (tri T (tri F B B) T) T T)) (nest T (tri F (tri T (tri F B B) T) T) T F F))
  (Base6.trans meet nest pullF (carry _ _ T F (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T
  F (Base6.symm meet nest pullF (nest F T (tri F B B) T T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eBTF (tri F T (tri F B B)))) (MetaClose.k1 carry pullF pullB meet
  nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F T (tri F B B) B T) (carry _ _ F T
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T F B B B))
  (Spine.Six.flip4FB carry pullF pullB meet nest eFBT T)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest T B B B T) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF T)
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B F T))))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest F B (tri B B F) T T)) (MetaClose.k1 carry pullF pullB meet nest T T (Base6.exch_of
  carry pullF pullB meet nest eFBT F)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T (tri
  (tri B B (tri B T F)) T T) T T F)) (MetaClose.k1 carry pullF pullB meet nest T F (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest T (tri B B (tri B T F)) T T T)) (MetaClose.k1 carry pullF pullB meet nest T T
  (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B
  T F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T B (tri B B T) F T)) (MetaClose.k1 carry
  pullF pullB meet nest F T (Base6.exch_of carry pullF pullB meet nest eTBF T))))))))))))) (nest (tri (tri (tri (tri B
  B (tri B F T)) F T) T T) T F) F B B B))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest (tri (tri (tri (tri B B (tri B F T)) F T) T T) T F) (tri F B B) B T B)
  (Base6.trans meet nest pullF (carry _ _ (tri (tri (tri (tri B B (tri B F T)) F T) T T) T F) B (Base6.symm meet nest
  pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT F))) (Base6.symm meet nest pullF (nest (tri (tri (tri (tri
  B B (tri B F T)) F T) T T) T F) (tri F F B) B B B)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB
  meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri (tri
  (tri B B (tri B F T)) F T) T T) T F (tri F F B) B) (carry _ _ (tri (tri (tri B B (tri B F T)) F T) T T) B
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F F F B))
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB T))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest (tri (tri (tri B B (tri B F T)) F T) T T) (tri T T F) F F B)) (Base6.trans meet
  nest pullF (MetaClose.k1 carry pullF pullB meet nest F B (Base6.symm meet nest pullF (nest (tri (tri (tri B B (tri B
  F T)) F T) T T) T T F F))) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB (tri (tri
  (tri (tri B B (tri B F T)) F T) T T) T T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest T F (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest
  T T (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T T (nest B B (tri B F T) F T)) (nest B
  (tri B (tri B F T) F) T T T))) (nest B (tri (tri B (tri B F T) F) T T) T T T))) (nest B (tri (tri (tri B (tri B F T)
  F) T T) T T) T T F)) (Base6.trans meet nest pullF (carry _ _ B F (Base6.symm meet nest pullF (Spine.Six.flip6FB
  carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest T) (tri B (tri B F
  T) F)))) (Base6.symm meet nest pullF (nest B (tri (tri (tri B (tri B F T) F) B B) B B) B B F))))) (Base6.trans meet
  nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT (tri B (tri (tri (tri B (tri B F T) F) B B) B B) B))
  (MetaClose.k1 carry pullF pullB meet nest F T (Base6.trans meet nest pullF (nest B (tri (tri (tri B (tri B F T) F) B
  B) B B) B F F) (Base6.trans meet nest pullF (carry _ _ B F (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF (tri
  (tri B (tri B F T) F) B B))) (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T B (Base6.trans meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest B (tri B F T) F B B) (Base6.symm meet nest pullF (nest B B F T (tri F B B))))) (Base6.trans
  meet nest pullF (nest (tri B B F) T (tri F B B) T B) (carry _ _ (tri B B F) B (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF h) (Base6.n23 carry pullF pullB meet nest F F B B F))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest (tri B B F) F F (tri B B F) B)) (Base6.trans meet nest pullF (MetaClose.k1 carry
  pullF pullB meet nest (tri B B F) B (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT
  B) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B F F F T) (Base6.exch_of carry pullF
  pullB meet nest eBFT T)))) (Base6.symm meet nest pullF (nest (tri F F (tri F T T)) B B F B))))))) (Base6.trans meet
  nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT (tri (tri F F (tri F T T)) B B)) (MetaClose.k1 carry
  pullF pullB meet nest B T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB
  meet nest B B (Base6.trans meet nest pullF (nest F F (tri F T T) B B) (Base6.trans meet nest pullF (carry _ _ F B
  (Base6.n23 carry pullF pullB meet nest F F T T B)) (Base6.symm meet nest pullF (nest F F F (tri T T B) B)))))
  (Base6.trans meet nest pullF (nest (tri F F F) (tri T T B) B B B) (carry _ _ (tri F F F) B (Base6.trans meet nest
  pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF T) (Base6.trans meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest T B B B F) (Base6.exch_of carry pullF pullB meet nest eTBF F)))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri F F F) B B (tri B F F) B)) (MetaClose.k1 carry
  pullF pullB meet nest (tri B F F) B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F B
  B) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB B))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest (tri T F (tri F F B)) B F F B)) (MetaClose.k1 carry pullF pullB meet nest F B
  (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F (tri F F B) B F) (MetaClose.k3 carry
  pullF pullB meet nest T F (Base6.trans meet nest pullF (nest F F B B F) h)))))))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest (tri T F (tri T (tri F B B) T)) F B B T) (MetaClose.k1 carry pullF pullB meet
  nest (tri F B B) T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F T (tri F B B) T))))
  (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri F T (tri F B B)) T (tri F B B) T)
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T (tri F T (tri F B B)) (Base6.symm meet nest
  pullF h)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri F T (tri F B B)) F (tri F B
  B) F))))))) (Base6.symm meet nest pullF (nest B (tri T (tri F T (tri F B B)) F) (tri F B B) F F))))))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT (tri B (tri T (tri F
  T (tri F B B)) F) (tri F B B)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F
  (Base6.trans meet nest pullF (nest B (tri T (tri F T (tri F B B)) F) (tri F B B) B F) (carry _ _ B F (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri T (tri F T (tri F B B)) F) F B B
  B)) (Spine.Six.flip4FB carry pullF pullB meet nest eFBT (tri T (tri F T (tri F B B)) F))) (Base6.trans meet nest
  pullF (MetaClose.k1 carry pullF pullB meet nest B T (nest T (tri F T (tri F B B)) F B B)) (Base6.trans meet nest
  pullF (nest T (tri (tri F T (tri F B B)) F B) B B T) (carry _ _ T T (Base6.trans meet nest pullF (Spine.Six.flip4FB
  carry pullF pullB meet nest eFBT (tri F T (tri F B B))) (MetaClose.k1 carry pullF pullB meet nest B T (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (nest F T (tri F B B) B B) (carry _ _ F B (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T F B B B)) (Spine.Six.flip4FB carry pullF pullB meet
  nest eFBT T)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T B B B T) (Base6.trans meet
  nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF T) (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest B B B F T))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F B (tri B B F) T
  B)) (MetaClose.k1 carry pullF pullB meet nest T B (Base6.exch_of carry pullF pullB meet nest eFBT F)))))))))))))
  (nest B (tri T (tri (tri (tri B B (tri B T F)) T B) B T) T) F F F)))))) (Base6.trans meet nest pullF (nest B (tri
  (tri T (tri (tri (tri B B (tri B T F)) T B) B T) T) F F) F B B) (carry _ _ B B (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB (tri T (tri (tri (tri B B (tri B T
  F)) T B) B T) T))) (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (MetaClose.k1 carry pullF pullB meet nest T F (Base6.symm meet nest pullF (nest T (tri (tri B B (tri B T F)) T
  B) B T T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest
  eBTF (tri T (tri (tri B B (tri B T F)) T B) B))) (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet
  nest pullF (nest T (tri (tri B B (tri B T F)) T B) B B T) (Base6.trans meet nest pullF (carry _ _ T T
  (Spine.Six.flip4FB carry pullF pullB meet nest eTBF (tri B B (tri B T F)))) (Base6.symm meet nest pullF (nest T (tri
  (tri B B (tri B T F)) B B) B F T))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Spine.Six.flip4FB
  carry pullF pullB meet nest eFTB (tri T (tri (tri B B (tri B T F)) B B) B)) (MetaClose.k1 carry pullF pullB meet
  nest T B (nest T (tri (tri B B (tri B T F)) B B) B T T))) (Base6.trans meet nest pullF (nest T (tri (tri (tri B B
  (tri B T F)) B B) B T) T T B) (carry _ _ T B (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eBTF (tri (tri B B (tri B T F)) B B)) (MetaClose.k1 carry pullF pullB
  meet nest T F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri B B (tri B T F)) B B T T)
  (Base6.glue_of carry pullF pullB meet nest B B (tri B T F) (tri B B T) T)) (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (nest B T F (tri B B T) T) (Base6.trans
  meet nest pullF (carry _ _ B T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest T F B B T)) (Base6.symm meet nest pullF h))) (Base6.n23 carry pullF pullB meet nest B F (tri F B B) F
  T)))) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF (tri (tri F B B) F T)))))))
  (Base6.trans meet nest pullF (nest T B (tri B B (tri (tri F B B) F T)) T F) (carry _ _ T F (Base6.trans meet nest
  pullF (Base6.n23 carry pullF pullB meet nest B B B (tri (tri F B B) F T) T) (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (carry _ _ B T (nest F B B F T))
  (Base6.n23 carry pullF pullB meet nest B F (tri B B F) T T))) (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest eTBF (tri (tri B B F) T T)))))))))))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest B (tri T (tri T (tri T B (tri B B (tri (tri B B F) T T))) F) B) F F B))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F B (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B T (tri T (tri T B (tri B B (tri
  (tri B B F) T T))) F) B F)) (MetaClose.k1 carry pullF pullB meet nest B F (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B T (Base6.n23 carry pullF pullB meet nest T T B (tri B B
  (tri (tri B B F) T T)) F)) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF (tri B (tri
  B B (tri (tri B B F) T T)) F)) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T F (carry _ _ B F (Base6.trans meet nest
  pullF (MetaClose.k3 carry pullF pullB meet nest B B (nest B B F T T)) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B F T) T)) (carry _ _ B T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eTBF T))))))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest T F B (tri B (tri T B (tri B B T)) T) F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest (tri T F B) B (tri T B (tri B B T)) T F)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
  nest T F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T F B B (tri T
  B (tri B B T))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri F B B) T B (tri B B
  T)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B (tri B B T) (Base6.symm meet nest
  pullF h)) (Base6.glue_of carry pullF pullB meet nest F (tri F B B) F B (tri B B T)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F (tri F B B) (Base6.exch_of carry pullF
  pullB meet nest eFBT T)) (Base6.symm meet nest pullF (nest F F B B (tri B B (tri B T T))))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F F B) B B B (tri B T T)))
  (MetaClose.k1 carry pullF pullB meet nest B (tri B T T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eFBT F) (Base6.glue_of carry pullF pullB meet nest F B B B T))
  (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT T) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B B T T))))))))) (nest (tri B (tri B B T) T) B (tri B T T) T F)))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest T T (tri B (tri B B T) T) (tri B (tri B T T) T) F)) (carry _ _ T F (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest T B (tri B B T) T (tri B (tri B T T) T))) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest T (tri B (tri B T T) T) (Base6.exch_of carry pullF pullB meet nest eTBF
  T)) (MetaClose.k3 carry pullF pullB meet nest (tri B B (tri B F T)) T (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (nest B B T T T)) (Spine.Six.flip4FB carry pullF pullB meet nest eBTF B))
  (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B T T T F) (Base6.exch_of carry pullF pullB
  meet nest eBTF F)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T (tri B B (tri B F T)) T
  (tri T T (tri T F F)) F)) (Base6.symm meet nest pullF (nest (tri T (tri B B (tri B F T)) T) T T (tri T F F) F)))))))
  (Base6.trans meet nest pullF (nest (tri (tri T (tri B B (tri B F T)) T) T T) (tri T F F) F B F) (Base6.trans meet
  nest pullF (carry _ _ (tri (tri T (tri B B (tri B F T)) T) T T) F (Base6.symm meet nest pullF (Spine.Six.flip4FB
  carry pullF pullB meet nest eTFB T))) (Base6.symm meet nest pullF (nest (tri (tri T (tri B B (tri B F T)) T) T T)
  (tri T T F) F F F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB
  meet nest F F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri (tri T (tri B B (tri B F T)) T) T
  T) T T F F)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest T T (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet nest
  pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B B F T))) (Base6.symm
  meet nest pullF (nest T (tri B B B) F T T))))) (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry
  pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest T) (tri T (tri B B B) F)))) (Base6.glue_of carry pullF pullB
  meet nest (tri (tri (tri T (tri B B B) F) F F) F F) F F F F)))) (Base6.trans meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest (tri (tri (tri T (tri B B B) F) F F) F F) F (tri F F F) F F) (Base6.glue_of carry pullF pullB
  meet nest (tri (tri T (tri B B B) F) F F) F F F (tri (tri F F F) F F)))) (Base6.trans meet nest pullF (Base6.glue_of
  carry pullF pullB meet nest (tri T (tri B B B) F) F F F (tri F F (tri (tri F F F) F F))) (Base6.trans meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest T (tri B B B) F F (tri F F (tri F F (tri (tri F F F) F F))))
  (MetaClose.k3 carry pullF pullB meet nest T (tri B B B) (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB
  meet nest (tri (tri F F F) F F)))))))) (nest T (tri B B B) (tri B B (tri B B (tri B B (tri (tri F F F) F F)))) F
  B))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T B (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ (tri B B B) F (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B B B (tri B B (tri (tri F F F) F F))))) (Base6.symm meet nest pullF (nest
  (tri B B B) B (tri B B B) (tri B B (tri (tri F F F) F F)) F))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (nest (tri (tri B B B) B (tri B B B)) B B (tri (tri F F F) F F) F)) (Base6.symm meet nest pullF (nest (tri
  (tri (tri B B B) B (tri B B B)) B B) (tri F F F) F F F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest F F (Base6.symm meet nest pullF (nest (tri (tri (tri B B B) B (tri B B B))
  B B) F F F F))) (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB
  eBTF eFTB meet nest T) (tri (tri (tri B B B) B (tri B B B)) B B))) (Base6.trans meet nest pullF (nest (tri (tri (tri
  (tri B B B) B (tri B B B)) B B) B B) B B B B) (MetaClose.k1 carry pullF pullB meet nest (tri B B B) B (MetaClose.k1
  carry pullF pullB meet nest B B (MetaClose.k1 carry pullF pullB meet nest B B (nest B B B B (tri B B B)))))))))
  (Base6.n23 carry pullF pullB meet nest T (tri (tri (tri B (tri B B B) (tri B B B)) B B) B B) (tri B B B) B B))
  (Base6.trans meet nest pullF (carry _ _ T (tri (tri B B B) B B) (Base6.glue_of carry pullF pullB meet nest (tri B
  (tri B B B) (tri B B B)) B B B B)) (Base6.n23 carry pullF pullB meet nest T (tri B (tri B B B) (tri B B B)) B (tri B
  B B) (tri (tri B B B) B B))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `T` on the two sides of `FTF` -/
theorem p13_FT_FTF (h : K (tri F (tri F T F) F) (tri T (tri F T F) T)) :
    K F T :=
  pullB (tri F (tri F F F) (tri F F F)) (tri F (tri F F F) (tri F F F)) _ _ (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of
  carry pullF pullB meet nest F (tri F (tri F F F) (tri F F F)) F (tri F F F) (tri F F F))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest (tri F (tri F (tri F F F) (tri F F F)) F) F F F (tri F F F))) (MetaClose.k1
  carry pullF pullB meet nest F (tri F F F) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F (tri F F F) (tri F F F) F)) (Base6.symm meet nest
  pullF (nest (tri F F (tri F F F)) F F F F)))) (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF
  pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest T) (tri F F (tri F F F))))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest (tri (tri (tri F F (tri F F F)) B B) B B) B B F (tri F F F)) (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest (tri (tri (tri F F (tri F F F)) B B) B B) (tri B B F) F F F)))
  (Base6.trans meet nest pullF (carry _ _ (tri (tri (tri F F (tri F F F)) B B) B B) F (Base6.trans meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest B F F F T) (Base6.exch_of carry pullF pullB meet nest eBFT T)))) (MetaClose.k1 carry pullF pullB meet nest
  (tri F F (tri F T T)) F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (nest F F (tri F F F) B B) (Base6.trans
  meet nest pullF (carry _ _ F B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F F F B))
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB F)))) (Base6.symm meet nest pullF
  (nest F (tri F T F) F F B))))) (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT (tri
  F (tri F T F) F)) (MetaClose.k1 carry pullF pullB meet nest B T (MetaClose.k1 carry pullF pullB meet nest B B h))))
  (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri T (tri F T F) T) B B B T) (Base6.trans
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri F T F) T B (tri B B T)) (MetaClose.k3 carry pullF
  pullB meet nest T (tri F T F) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF T)
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B F T))))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F T F (tri B (tri B B F) T)) (Base6.trans meet
  nest pullF (MetaClose.k3 carry pullF pullB meet nest T F (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F B (tri B B F) T)) (carry _ _ T T (Base6.trans
  meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT F) (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest B B B T F))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T B (tri B B T)
  F T)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F T (Base6.trans meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eTBF T) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest B B B F T)))) (Base6.glue_of carry pullF pullB meet nest B (tri B B F) T F T))))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T F B (tri B B F) (tri T F T))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (carry _ _ T (tri T F T) (Base6.exch_of carry pullF pullB meet nest eFBT F)) (Base6.symm meet nest
  pullF (nest T B B (tri B T F) (tri T F T)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest
  (tri T B B) B T F (tri T F T)) (MetaClose.k3 carry pullF pullB meet nest (tri T B B) B (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F T F T)) (Base6.symm meet nest pullF
  h))))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest (tri (tri T B B) B (tri F (tri F T F) F)) F F (tri F T T) F)) (MetaClose.k1 carry pullF pullB meet
  nest (tri F T T) F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
  nest F F (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri T B B) B F (tri F T F) F)))
  (nest (tri (tri T B B) B F) (tri F T F) F F F)) (Base6.trans meet nest pullF (carry _ _ (tri (tri T B B) B F) F
  (Spine.Six.flip4FB carry pullF pullB meet nest eTFB F)) (MetaClose.k1 carry pullF pullB meet nest (tri (tri F F F) F
  B) F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T B B B F) (Base6.exch_of carry pullF
  pullB meet nest eTBF F))))))) (Base6.trans meet nest pullF (nest (tri B B (tri B F F)) (tri (tri F F F) F B) F (tri
  F T T) F) (nest B B (tri B F F) (tri (tri (tri F F F) F B) F (tri F T T)) F))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ B F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23
  carry pullF pullB meet nest B B F F (tri (tri (tri F F F) F B) F (tri F T T))) (MetaClose.k3 carry pullF pullB meet
  nest B B (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri (tri F F F) F B) F F T T)) (Base6.trans meet
  nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F F F) F B (tri F F T) T) (Base6.glue_of carry pullF
  pullB meet nest F F F F (tri B (tri F F T) T))))) (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet
  nest (tri B (tri F F T) T))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (ThmEN.lapF carry pullF
  pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri B B (tri B (tri F F T) T)))) (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest F F (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F B B (tri B (tri F F T) T)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F F B) B B
  (tri F F T) T)) (MetaClose.k1 carry pullF pullB meet nest (tri F F T) T (Spine.Six.flip4FB carry pullF pullB meet
  nest eFBT F)))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F (tri (tri (tri F B B) B
  T) (tri F F T) T))))))) (Base6.symm meet nest pullF (nest B F (tri F F F) (tri (tri (tri F B B) B T) (tri F F T) T)
  F))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri (tri (tri F B B) B T) (tri F F T)
  T) F (Base6.exch_of carry pullF pullB meet nest eBFT F)) (Base6.symm meet nest pullF (nest (tri F F (tri F T F))
  (tri (tri F B B) B T) (tri F F T) T F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T F (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest (tri F F (tri F T F)) (tri F B B) B T (tri F F T))) (Base6.trans meet nest
  pullF (MetaClose.k1 carry pullF pullB meet nest T (tri F F T) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri F F (tri F T F)) F B B B)) (Base6.trans
  meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (nest F F (tri F T F) F
  B) (Base6.trans meet nest pullF (carry _ _ F B h) (Base6.symm meet nest pullF (nest F T (tri F T F) T B)))))
  (Spine.Six.flip4FB carry pullF pullB meet nest eTBF (tri F T (tri F T F))))) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest B F (Base6.trans meet nest pullF (nest F T (tri F T F) B B) (Base6.trans
  meet nest pullF (carry _ _ F B (Base6.n23 carry pullF pullB meet nest T F T F B)) (Base6.symm meet nest pullF (nest
  F T F (tri T F B) B))))) (Base6.trans meet nest pullF (nest (tri F T F) (tri T F B) B B F) (carry _ _ (tri F T F) F
  (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT T) (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest T B B B T) (Base6.exch_of carry pullF pullB meet nest eTBF T)))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri F T F) B B (tri B F
  T) F)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri B F T) F (nest F T F B B))
  (Base6.n23 carry pullF pullB meet nest (tri F (tri T F B) B) B F T F))) (Base6.trans meet nest pullF (nest F (tri T
  F B) B B (tri F T F)) (Base6.trans meet nest pullF (carry _ _ F (tri F T F) (Spine.Six.flip4FB carry pullF pullB
  meet nest eFBT T)) (Base6.symm meet nest pullF (nest F (tri T B B) B T (tri F T F)))))))) (nest (tri F (tri T B B)
  B) T (tri F T F) T (tri F F T)))) (Base6.trans meet nest pullF (carry _ _ (tri F (tri T B B) B) (tri F F T)
  (Base6.symm meet nest pullF h)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest (tri F (tri T B B) B) (tri F (tri F T F) F) F F T)) (MetaClose.k1 carry pullF pullB meet nest F T
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F (tri T B B) B) F (tri F T F) F F)
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri F (tri T B B) B) F (Spine.Six.flip4FB
  carry pullF pullB meet nest eTFB F)) (MetaClose.k1 carry pullF pullB meet nest F (tri (tri F F F) F B) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (nest F T B B B)) (Spine.Six.flip4FB carry pullF pullB meet nest eTBF
  F)))))))))) (Base6.trans meet nest pullF (nest (tri (tri (tri F B B) B F) F (tri (tri F F F) F B)) F T T F)
  (Base6.glue_of carry pullF pullB meet nest (tri (tri F B B) B F) F (tri (tri F F F) F B) (tri F T T) F)))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F B B) B F
  F (tri (tri (tri F F F) F B) (tri F T T) F)) (MetaClose.k3 carry pullF pullB meet nest (tri F B B) B (Base6.trans
  meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest (tri F F F) F B (tri F T T) F) (Base6.glue_of carry pullF pullB meet nest F F F F (tri B (tri
  F T T) F)))) (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri B (tri F T T) F)))))
  (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F B B B (tri B B (tri B B (tri B B (tri B
  (tri F T T) F))))) (MetaClose.k3 carry pullF pullB meet nest F B (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri B B (tri B (tri F T T) F))))
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (MetaClose.k3 carry pullF pullB meet nest
  F F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F B B (tri
  B (tri F T T) F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
  nest (tri F F B) B B (tri F T T) F)) (MetaClose.k1 carry pullF pullB meet nest (tri F T T) F (Spine.Six.flip4FB
  carry pullF pullB meet nest eFBT F)))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F
  (tri (tri (tri F B B) B T) (tri F T T) F))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B F (tri F F F)
  (tri (tri (tri F B B) B T) (tri F T T) F))) (carry _ _ F (tri (tri (tri F B B) B T) (tri F T T) F) (Base6.exch_of
  carry pullF pullB meet nest eBFT F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest F (tri F F (tri F T F)) (tri (tri F B B) B T) (tri F T T) F)) (carry _ _ F F (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest (tri F F (tri F T F)) (tri F B B) B T (tri F T T))) (MetaClose.k1 carry pullF pullB meet nest T
  (tri F T T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest (tri F F (tri F T F)) F B B B)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
  nest B B (Base6.trans meet nest pullF (nest F F (tri F T F) F B) (Base6.trans meet nest pullF (carry _ _ F B h)
  (Base6.symm meet nest pullF (nest F T (tri F T F) T B))))) (Spine.Six.flip4FB carry pullF pullB meet nest eTBF (tri
  F T (tri F T F))))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B F (Base6.trans meet
  nest pullF (nest F T (tri F T F) B B) (Base6.trans meet nest pullF (carry _ _ F B (Base6.n23 carry pullF pullB meet
  nest T F T F B)) (Base6.symm meet nest pullF (nest F T F (tri T F B) B))))) (Base6.trans meet nest pullF (nest (tri
  F T F) (tri T F B) B B F) (carry _ _ (tri F T F) F (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB
  meet nest eFBT T) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T B B B T) (Base6.exch_of
  carry pullF pullB meet nest eTBF T))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest (tri F T F) B B (tri B F T) F)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
  nest (tri B F T) F (nest F T F B B)) (Base6.n23 carry pullF pullB meet nest (tri F (tri T F B) B) B F T F)))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F (tri T F B) B B (tri F T F)) (carry _ _ F (tri F T
  F) (Spine.Six.flip4FB carry pullF pullB meet nest eFBT T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest F (tri T B B) B T (tri F T F))) (MetaClose.k1 carry pullF pullB meet nest T (tri F T F) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest F T B B B)) (Spine.Six.flip4FB carry pullF pullB meet nest eTBF F)))))))))
  (Base6.trans meet nest pullF (nest (tri (tri F B B) B F) T (tri F T F) T (tri F T T)) (carry _ _ (tri (tri F B B) B
  F) (tri F T T) (Base6.trans meet nest pullF (Base6.symm meet nest pullF h) (Base6.symm meet nest pullF (nest F F T F
  F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri (tri F
  B B) B F) (tri F F T) F F (tri F T T)) (nest (tri F B B) B F (tri F F T) (tri F F (tri F T T)))) (Base6.trans meet
  nest pullF (carry _ _ (tri F B B) (tri F F (tri F T T)) (Base6.trans meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest eBFT T) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T T)))) (nest F B B
  (tri F (tri F F T) T) (tri F F (tri F T T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ F (tri F F (tri F T T)) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B F (tri F F T) T)) (carry _ _ B T
  (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT T) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F F F T T))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest
  B F (tri F F T) T T)) (MetaClose.k1 carry pullF pullB meet nest T T (Base6.exch_of carry pullF pullB meet nest eBFT
  T))))) (MetaClose.k3 carry pullF pullB meet nest F (tri (tri F F (tri F T T)) T T) (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eBFT T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest
  F (tri F F (tri F T T)) T T (tri B F (tri F F T)))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest (tri F (tri F F (tri F T T)) T) T B F (tri F F T))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (MetaClose.k1 carry pullF pullB meet nest F (tri F F T) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
  pullB meet nest T B (Base6.trans meet nest pullF (carry _ _ F T (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F F F T T))) (Base6.symm meet nest pullF (nest F F (tri F F T) T T)))) (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eFTB (tri F F (tri F F T)))))) (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri (tri (tri F F (tri F F T)) F T) T T) F F F T))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT (tri (tri (tri F F (tri F
  F T)) F T) T T))) (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (MetaClose.k1 carry pullF pullB meet nest B F (nest (tri F F (tri F F T)) F T T T)) (nest (tri F F (tri F F
  T)) (tri F T T) T B F)) (Base6.trans meet nest pullF (carry _ _ (tri F F (tri F F T)) F (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eFTB F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest (tri F F (tri F F T)) (tri F F T) T T F)) (MetaClose.k1 carry pullF pullB meet nest T F (Base6.trans meet nest
  pullF (nest F F (tri F F T) (tri F F T) T) (carry _ _ F T (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F (tri F F T) F F T)) (carry _ _ F T (Base6.trans meet nest pullF (nest F F T
  F F) h))))))))))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest
  F (tri (tri F (tri F (tri T (tri F T F) T) T) T) T F) F F F)) (MetaClose.k1 carry pullF pullB meet nest F F
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest F (tri F (tri F (tri T (tri F T F) T) T) T) T F F)) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (nest F F (tri F (tri T (tri F T F) T) T) T T)) (Base6.trans meet nest pullF (MetaClose.k1 carry
  pullF pullB meet nest T T (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.n23
  carry pullF pullB meet nest F T (tri F T F) T T)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eBFT (tri (tri F T F) T T))) (MetaClose.k3 carry pullF pullB meet nest B
  F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest F F (tri F T F) T T)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T T
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT F))) (nest B F (tri F F F) T T)))
  (Base6.trans meet nest pullF (carry _ _ B T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F F F
  T)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT F))
  (nest F B F F F)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F (tri B F F) F T)
  (MetaClose.k3 carry pullF pullB meet nest B F (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet
  nest eBFT B)))))))))) (nest B F (tri B F (tri (tri B B F) F F)) T T))) (Base6.trans meet nest pullF (carry _ _ B T
  (Base6.trans meet nest pullF (carry _ _ F T (MetaClose.k3 carry pullF pullB meet nest B F (nest B B F F F)))
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F B F (tri B (tri B F F) F) T) (MetaClose.k3
  carry pullF pullB meet nest F B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F B (tri B F F) F T) (MetaClose.k3 carry pullF pullB meet nest F B (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest F B (tri B B F) F F)) (MetaClose.k1 carry pullF pullB meet nest F F
  (Base6.exch_of carry pullF pullB meet nest eFBT F)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest B F B (tri (tri B B (tri B T F)) F F) T)) (Base6.symm meet nest pullF (nest (tri B F B) (tri B B (tri B T F))
  F F T)))))) (nest (tri (tri B F B) (tri B B (tri B T F)) F) F T F F))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B F B) (tri B B (tri B T F)) F (tri F T F) F)
  (MetaClose.k3 carry pullF pullB meet nest (tri B F B) (tri B B (tri B T F)) h)) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest (tri B F B) B B (tri B T F) (tri T (tri F T F) T))) (MetaClose.k3 carry pullF
  pullB meet nest (tri (tri B F B) B B) (tri B T F) (Base6.symm meet nest pullF (nest T F T F T)))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest (tri (tri B F B) B B) (tri B T F) (tri T F T) F T)) (carry _ _ (tri (tri B F B) B B) T
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest B T F (tri T F T) F) (Base6.trans meet nest pullF
  (carry _ _ B F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F T
  F T)) (Base6.symm meet nest pullF h))) (Base6.n23 carry pullF pullB meet nest B F (tri F T F) F F))) (Base6.trans
  meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B F (Spine.Six.flip4FB carry pullF pullB meet nest eTFB
  F)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B F (tri F F
  F) F B)) (MetaClose.k1 carry pullF pullB meet nest F B (Base6.exch_of carry pullF pullB meet nest eBFT F)))))))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri (tri F F (tri F T F)) F B) T (nest B F B
  B B)) (carry _ _ (tri B (tri F B B) B) T (nest F F (tri F T F) F B)))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (nest (tri B (tri F B B) B) F (tri F (tri F T F) F) B T)) (MetaClose.k1
  carry pullF pullB meet nest B T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (nest B (tri F B B) B F (tri F (tri F T F) F)) (carry _ _ B (tri F (tri F T F) F) (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eTBF F)))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest B (tri (tri F T B) B B) h) (carry _ _ B (tri T (tri F T F) T) (nest F T B B B)))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri F
  (tri T B B) B) T (tri F T F) T)) (carry _ _ B T (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest F (tri T B B) B T (tri F T F)) (carry _ _ F (tri F T F) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT T)) (nest T F B B B))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri T (tri F B B)
  B) F T F)) (carry _ _ F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T (tri F B B) B F T)
  (carry _ _ T T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet
  nest eTBF F)) (nest F T B B B)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F (tri T B
  B) B T) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T F (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT T)) (nest T F B B B))) (Base6.symm
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F T (tri F B B) B)))))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri T F T) (tri F B B) B F) (MetaClose.k3
  carry pullF pullB meet nest F (tri T F T) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest
  eTBF F)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F
  (tri T F T) (tri F T B) B B)) (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri T F T) F T
  B)) (carry _ _ F B (Base6.trans meet nest pullF (nest T F T F T) (Base6.symm meet nest pullF h)))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (nest F F (tri F T F) F B)) (MetaClose.k1 carry pullF pullB meet nest F B
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT F))))))))))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest B (tri (tri B F (tri F F F)) F B) B B T)) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest B T (Base6.symm meet nest pullF (nest B (tri B F (tri F F F)) F B B)))
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT (tri B (tri B F (tri F F F))
  F))))))))) (Base6.trans meet nest pullF (nest (tri (tri B (tri B F (tri F F F)) F) F B) B B B T) (Base6.glue_of
  carry pullF pullB meet nest (tri B (tri B F (tri F F F)) F) F B (tri B B B) T))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest B (tri B F (tri F F F)) F F (tri B (tri B B B) T)) (Base6.n23 carry pullF pullB meet nest B B F (tri
  F F F) (tri F F (tri B (tri B B B) T)))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F (tri F F (tri B (tri B B B) T)))
  (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri B (tri B B B) T)))) (ThmEN.lapF carry
  pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest (tri B B (tri B (tri B B B) T))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest T T T T (tri B B (tri B (tri B B B) T))))) (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest T T T (tri T T T) (tri B B (tri B (tri B B B) T))))) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri T T (tri T T T)) B B (tri B (tri B B B) T)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri (tri T T (tri T T T)) B B) B (tri B B B)
  T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T T
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri (tri T T (tri T T T)) B B) B B B B)) (Spine.Six.flip6FB carry pullF
  pullB meet nest (ThmEN.lapF carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest T) (tri T T (tri T T T))))
  (Base6.trans meet nest pullF (nest (tri (tri T T (tri T T T)) T T) T T T T) (Base6.glue_of carry pullF pullB meet
  nest (tri T T (tri T T T)) T T (tri T T T) T))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest T T (tri T T T) T (tri T (tri T T T) T)) (MetaClose.k3 carry pullF pullB
  meet nest T T (Base6.glue_of carry pullF pullB meet nest T T T T (tri T (tri T T T) T)))) (Base6.trans meet nest
  pullF (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri T (tri T T T) T)) (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F F F F (tri F F (tri T (tri T T T) T)))))))) (Base6.symm meet
  nest pullF (nest T F (tri F F F) (tri F F (tri T (tri T T T) T)) T))) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest (tri T F (tri F F F)) F F (tri T (tri T T T) T) T)) (Base6.symm meet nest pullF (nest (tri (tri T F
  (tri F F F)) F F) T (tri T T T) T T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1
  carry pullF pullB meet nest T T (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri T F
  (tri F F F)) F F) T T T T))) (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eBFT eTFB
  eFTB eBTF eFBT eTBF meet nest T) (tri (tri T F (tri F F F)) F F))) (Base6.trans meet nest pullF (nest (tri (tri (tri
  T F (tri F F F)) F F) F F) F F F F) (MetaClose.k1 carry pullF pullB meet nest (tri F F F) F (Base6.trans meet nest
  pullF (nest (tri T F (tri F F F)) F F F F) (nest T F (tri F F F) (tri F F F) F)))))))))) (Base6.trans meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest (tri T (tri F (tri F F F) (tri F F F)) F) (tri F F F) F F F)
  (Base6.glue_of carry pullF pullB meet nest T (tri F (tri F F F) (tri F F F)) F (tri F F F) (tri F F F)))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `T` on the two sides of `FTT` -/
theorem p13_FT_FTT (h : K (tri F (tri F T T) F) (tri T (tri F T T) T)) :
    K F T :=
  pullB (tri (tri B B B) B B) (tri B (tri B B B) (tri B B B)) _ _ (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest F (tri (tri B B B) B B) B (tri B B B) (tri B B B))) (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F (tri (tri (tri B B B) B B) B (tri B B B)) B B B))) (Base6.trans
  meet nest pullF (carry _ _ F B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest B (tri B B B) (nest B B B B B)) (Base6.symm meet nest pullF (Base6.glue_of
  carry pullF pullB meet nest (tri B (tri B B B) B) B B B B)))) (Base6.symm meet nest pullF (Spine.Six.flip6FB carry
  pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest T) (tri B (tri B B B)
  B)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest B (tri
  B B B) B F F) (carry _ _ B F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF
  pullB meet nest eTBF B)) (nest B T B B B)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B
  (tri T B B) B F) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (Base6.symm meet nest
  pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF T))) (Base6.symm meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest B B (tri T T B) B B)))))) (nest (tri B B (tri T T B)) B B F F))) (Base6.trans meet nest pullF
  (nest (tri B B (tri T T B)) (tri B B F) F F F) (carry _ _ (tri B B (tri T T B)) F (Base6.trans meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest B F F F T) (Base6.exch_of carry pullF pullB meet nest eBFT T))))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B B (tri T T B)) F F (tri F T T) F)
  (MetaClose.k3 carry pullF pullB meet nest (tri B B (tri T T B)) F (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF h (Base6.symm meet nest pullF (nest T F T T T))) (Base6.trans meet nest pullF (Spine.Six.flip4FB carry
  pullF pullB meet nest eFTB T) (nest T T T T B))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest (tri B B (tri T T B)) F T (tri T T T) B)) (Base6.trans meet nest pullF (carry
  _ _ (tri B B (tri T T B)) B (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB T)
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T B T)))) (nest B B (tri T T B) (tri T (tri T
  T B) T) B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ B B
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B T T B (tri T (tri T T B) T)) (Base6.trans meet
  nest pullF (MetaClose.k3 carry pullF pullB meet nest B T (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T B T (tri T T B) T)) (Base6.trans meet nest pullF (carry _ _ T T
  (Base6.exch_of carry pullF pullB meet nest eBTF B)) (Base6.n23 carry pullF pullB meet nest T T T (tri T F B) T))))
  (Base6.exch_of carry pullF pullB meet nest eBTF (tri T (tri T F B) T))))) (Base6.n23 carry pullF pullB meet nest B T
  T (tri T F (tri T (tri T F B) T)) B)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B T
  (Base6.n23 carry pullF pullB meet nest T T F (tri T (tri T F B) T) B)) (Base6.trans meet nest pullF (Base6.exch_of
  carry pullF pullB meet nest eBTF (tri F (tri T (tri T F B) T) B)) (MetaClose.k3 carry pullF pullB meet nest T T
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T F (Base6.symm
  meet nest pullF (nest F T (tri T F B) T B))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F
  (tri F T (tri T F B)) T B))) (Base6.trans meet nest pullF (carry _ _ T B (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (carry _ _ F T (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F T T F B)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F (tri F T T) F B T)) (MetaClose.k1 carry pullF pullB
  meet nest B T h))) (Base6.trans meet nest pullF (nest T (tri F T T) T B T) (Base6.trans meet nest pullF (carry _ _ T
  T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFTB F))
  (Base6.glue_of carry pullF pullB meet nest F F T T T))) (Base6.symm meet nest pullF (nest T F F (tri T T T) T))))))
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri T F F) (tri T T T) T B) (MetaClose.k3
  carry pullF pullB meet nest T (tri T F F) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eFTB T)) (Base6.trans meet nest pullF (nest T F T T T) (Base6.symm
  meet nest pullF h))))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T T (tri T F F) (tri F (tri F T T) F))) (Base6.trans meet nest pullF (carry
  _ _ T (tri F (tri F T T) F) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eBTF F)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest B T T T F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB
  meet nest eBTF B)) (nest B B T T T)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri B
  (tri B T T) T) F (tri F T T) F)))) (Base6.trans meet nest pullF (carry _ _ T F (Base6.trans meet nest pullF (nest B
  (tri B T T) T F (tri F T T)) (Base6.trans meet nest pullF (carry _ _ B (tri F T T) (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eBTF B))) (Base6.n23 carry pullF pullB meet nest B (tri B B T) T T
  (tri F T T))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T B (tri B B T) (tri T T (tri F T T))
  F)) (MetaClose.k1 carry pullF pullB meet nest (tri T T (tri F T T)) F (Base6.exch_of carry pullF pullB meet nest
  eTBF T)))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri B B (tri B F T)) (tri T T
  (tri F T T)) F B) (Base6.n23 carry pullF pullB meet nest F B B (tri B F T) (tri (tri T T (tri F T T)) F B)))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F B (Base6.n23
  carry pullF pullB meet nest B B F T (tri (tri T T (tri F T T)) F B))) (Base6.exch_of carry pullF pullB meet nest
  eFBT (tri F T (tri (tri T T (tri F T T)) F B)))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet
  nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B T
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F T (Base6.glue_of carry pullF pullB meet
  nest T T (tri F T T) F B)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F T T T (tri (tri
  F T T) F B))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T (tri F T T) T (tri (tri F T
  T) F B)))) (Base6.trans meet nest pullF (carry _ _ B (tri (tri F T T) F B) (Base6.symm meet nest pullF h))
  (Base6.n23 carry pullF pullB meet nest B F (tri F T T) F (tri (tri F T T) F B))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF (tri (tri F T T) F (tri (tri F T T) F
  B)))) (MetaClose.k3 carry pullF pullB meet nest T B (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
  meet nest B B (Base6.glue_of carry pullF pullB meet nest F T T F (tri (tri F T T) F B))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B F T (tri T F (tri (tri F T T) F B)))))))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest T B B (tri B F T) (tri T F (tri (tri F T T) F B)))) (carry _ _ T (tri T F (tri (tri F T T) F B))
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF T)))) (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T B (tri B B T) (tri T F (tri (tri F T T) F B))) (Base6.trans meet nest
  pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B T (tri T F (tri (tri F T T) F B)))
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT (tri T F (tri (tri F T T) F B)))))
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F B (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest B B T F (tri (tri F T T) F B)))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest F B B (tri B T F) (tri (tri F T T) F B))) (carry _ _ F (tri (tri F T T)
  F B) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry
  pullF pullB meet nest eFBT F)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F B B B F)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF F))
  (nest F T B B B))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F (tri F (tri T B B) B) (tri F T T) F B)) (carry _ _ F B (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri F (tri T B B) B) F T T F))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T F (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (nest F (tri T B B) B F T) (carry _ _ F T (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eTBF T)) (nest T T B B B)))) (Base6.trans meet nest pullF (Base6.n23
  carry pullF pullB meet nest F T (tri T B B) B T) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet
  nest F T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest
  eFBT T)) (nest T F B B B))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F T T (tri F B B)
  B)))))) (nest (tri F T T) (tri F B B) B T F))) (Base6.trans meet nest pullF (carry _ _ (tri F T T) F (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT F)) (nest F F B B
  B))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F T T) F (tri F B B) B F)
  (MetaClose.k3 carry pullF pullB meet nest (tri F T T) F (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF
  pullB meet nest eTBF F)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F (tri F T T) F (tri
  (tri F T B) B B) B)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri (tri F T B) B B) B
  (Base6.trans meet nest pullF h (Base6.symm meet nest pullF (nest T F T T T)))) (nest (tri T F T) T T (tri (tri F T
  B) B B) B)))))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T F T) (tri T T (tri
  (tri F T B) B B)) B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB
  meet nest (tri T T (tri (tri F T B) B B)) B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  eBTF T))) (nest B T (tri T T T) (tri T T (tri (tri F T B) B B)) B)) (Base6.trans meet nest pullF (carry _ _ B B
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T T (tri T T
  (tri (tri F T B) B B))) (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri (tri F T B) B
  B))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F T B) B B)) (MetaClose.k1 carry pullF pullB
  meet nest B B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT B)))) (Base6.trans meet
  nest pullF (nest B F (tri F F B) B B) (carry _ _ B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F F F B B) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest eTFB B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T
  F F F B)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB T)))))))) (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri (tri T T F) F F) B)))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F B (tri (tri T T F) F F)) B)) (carry
  _ _ F B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry
  pullF pullB meet nest eTFB (tri (tri T T F) F F))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet
  nest T F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F
  (tri T T F) F F)) (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest F F T T F)) h)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest T F (tri T (tri F T T) T) F F)))) (Base6.trans meet nest pullF (carry _ _ T F (Base6.trans meet nest
  pullF (carry _ _ F F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T F T T T)) (Spine.Six.flip4FB
  carry pullF pullB meet nest eFTB T))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri T T
  T) T B F) (Base6.symm meet nest pullF (nest F T T T (tri T B F)))))) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest T (tri F T T) T (tri T B F) F)) (MetaClose.k1 carry pullF pullB meet nest (tri T B F) F (Base6.symm
  meet nest pullF h)))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B F (tri (tri F (tri F T
  T) F) (tri T B F) F) B B)) (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest
  B F (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri T B F) F (Base6.n23 carry pullF
  pullB meet nest F F T T F)) (Base6.glue_of carry pullF pullB meet nest F F (tri T T F) (tri T B F) F))) (Base6.trans
  meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT (tri (tri T T F) (tri T B F) F)) (MetaClose.k3 carry
  pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
  meet nest F T (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T T F) T B F F) (nest T T F T
  (tri B F F)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T T (tri T F T) (tri B F F))))
  (Base6.trans meet nest pullF (carry _ _ F (tri B F F) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
  meet nest eBTF T))) (Base6.n23 carry pullF pullB meet nest F B T (tri T T T) (tri B F F))))))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB
  (tri T (tri T T T) (tri B F F)))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F F F
  (tri T (tri T T T) (tri B F F))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest (tri T F F) F T (tri T T T) (tri B F F))) (MetaClose.k1 carry pullF pullB meet nest (tri T T
  T) (tri B F F) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT T)))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (nest (tri T B F) F F (tri T T T) (tri B F F)) (Base6.trans meet nest
  pullF (carry _ _ (tri T B F) (tri B F F) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.glue_of carry pullF pullB meet nest F F T T T)) (Spine.Six.flip4FB carry pullF pullB meet nest
  eFTB F)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F T T T B) (Base6.exch_of carry
  pullF pullB meet nest eFTB B)))) (Base6.symm meet nest pullF (nest (tri T B F) T T (tri T B B) (tri B F F)))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri (tri T B F) T
  T) T B B (tri B F F)) (MetaClose.k3 carry pullF pullB meet nest (tri (tri T B F) T T) T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eTBF F)))) (Base6.trans meet nest pullF (nest (tri T B F) T T T (tri T B
  (tri B B F))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T B F) (tri T T T) T B (tri B
  B F))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ (tri T
  B F) (tri B B F) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet
  nest eFTB T)) (Base6.trans meet nest pullF (nest T F T T T) (Base6.symm meet nest pullF h)))) (Base6.trans meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest T B F (tri F (tri F T T) F) (tri B B F)) (MetaClose.k3 carry pullF
  pullB meet nest T B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F
  (tri F T T) F (tri B B F))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F (tri B B F)
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT T))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B F F F T))
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B))))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest (tri (tri B B F) F F) F B B F)))) (Base6.trans meet nest pullF (nest (tri B B
  F) F F (tri F B B) F) (Base6.trans meet nest pullF (carry _ _ (tri B B F) F (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB B)) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.glue_of carry pullF pullB meet nest T F F F B)) (Base6.symm meet nest pullF (Spine.Six.flip4FB
  carry pullF pullB meet nest eTFB T))))) (Base6.glue_of carry pullF pullB meet nest B B F (tri (tri T T F) F F)
  F))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF
  (tri F (tri (tri T T F) F F) F)) (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B F (Base6.trans meet nest pullF (Base6.n23
  carry pullF pullB meet nest F (tri T T F) F F F) (Base6.symm meet nest pullF (nest F T T F (tri F F F)))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F (tri F T T) F
  (tri F F F))) (carry _ _ B (tri F F F) (Base6.trans meet nest pullF h (Base6.symm meet nest pullF (nest T F T T
  T)))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri T F T) T T (tri F F F))
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B (tri T F T) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T F F F))
  (Spine.Six.flip4FB carry pullF pullB meet nest eTFB T)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest T F F F B) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB B)
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B B)))))) (Base6.n23 carry pullF pullB meet
  nest B T F T (tri F (tri F F B) B))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of
  carry pullF pullB meet nest eFBT (tri F T (tri F (tri F F B) B)))) (MetaClose.k3 carry pullF pullB meet nest F B
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T F (tri F F B) B)) (carry _ _
  F B (Base6.exch_of carry pullF pullB meet nest eTFB B)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest B B F (tri F F (tri F B B)) B)) (Base6.symm meet nest pullF (nest (tri B
  B F) F F (tri F B B) B)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri F B B) B
  (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B) (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest B F F F T) (Base6.exch_of carry pullF pullB meet nest eBFT T))))
  (Base6.trans meet nest pullF (nest F F (tri F T T) (tri F B B) B) (carry _ _ F B (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest F (tri F T T) F B B)) (MetaClose.k1 carry pullF pullB meet nest B B h)) (Base6.trans meet nest pullF
  (nest T (tri F T T) T B B) (carry _ _ T B (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eFTB F)) (nest F F T T T))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F (tri F T T) T B) (MetaClose.k3 carry pullF
  pullB meet nest T F (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFTB F))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F (tri F F T)
  T T)) (MetaClose.k1 carry pullF pullB meet nest T T (Base6.exch_of carry pullF pullB meet nest eTFB T)))))))))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F B F (tri (tri F F (tri F B T)) T T) B)) (Base6.trans meet nest pullF (carry _ _ F B (Base6.trans meet
  nest pullF (MetaClose.k3 carry pullF pullB meet nest B F (Base6.glue_of carry pullF pullB meet nest F F (tri F B T)
  T T)) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT (tri (tri F B T) T T))
  (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest
  F T (Spine.Six.flip4FB carry pullF pullB meet nest eBTF F)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F T (tri F T T) T F)) (carry _ _ F F (Base6.symm meet nest pullF h))))))))
  (Base6.n23 carry pullF pullB meet nest F F F (tri F (tri F (tri F T T) F) F) B))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.n23
  carry pullF pullB meet nest F F (tri F (tri F T T) F) F B) (MetaClose.k3 carry pullF pullB meet nest F F
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F B (Base6.n23 carry pullF pullB meet nest F
  F T T F)) (Base6.glue_of carry pullF pullB meet nest F F (tri T T F) F B))))) (Base6.symm meet nest pullF
  (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri (tri T T F) F B)))) (Base6.trans meet
  nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest T T (MetaClose.k3 carry pullF pullB meet nest T T (Base6.glue_of carry
  pullF pullB meet nest T T F F B))) (Base6.trans meet nest pullF (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF
  eFBT eTBF meet nest (tri F F B)) (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest B)) (MetaClose.k3
  carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest T T T T B)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry
  pullF pullB meet nest eFTB T))) (Base6.trans meet nest pullF (nest T F T T T) (Base6.symm meet nest pullF h))))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F F T T (tri F (tri F T T) F))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F
  (tri F T T) F (tri F T T) F))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri F T T) F
  (Base6.trans meet nest pullF h (Base6.n23 carry pullF pullB meet nest T F T T T))) (Base6.glue_of carry pullF pullB
  meet nest T F (tri T T T) (tri F T T) F))))) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  eBTF (tri (tri T T T) (tri F T T) F)))))))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest B T (tri T T (tri (tri T T T) (tri F T T) F)) B B)
  (carry _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri (tri T T T) (tri F T
  T) F) B) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T (tri T T T) (tri F T T) F B) (Base6.n23 carry pullF pullB meet nest T T T T
  (tri (tri F T T) F B)))) (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri (tri F T T) F
  B)))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F (tri F F (tri F F (tri (tri F T T)
  F B))) B) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B F (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri (tri F T T) F B)) B)
  (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F
  F F (tri (tri F T T) F B) B) (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (carry _ _ F
  B (nest F T T F B)) (Base6.n23 carry pullF pullB meet nest F F (tri T T F) B B)))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri (tri T T F) B
  B))) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet
  nest T T (MetaClose.k3 carry pullF pullB meet nest T T (Base6.glue_of carry pullF pullB meet nest T T F B B)))
  (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri F B B))))))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B F T T (tri F F (tri F F (tri F F (tri F B B))))))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B (tri F T
  T) F F (tri F F (tri F F (tri F B B))))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri
  B (tri F T T) F) F F F (tri F F (tri F B B))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri (tri B (tri F T T) F) F F) F F F (tri F B B))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri (tri B (tri F T T) F) F
  F) F F) F F B B)) (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eBFT
  eTFB eFTB eBTF eFBT eTBF meet nest T) (tri B (tri F T T) F))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
  pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
  nest T T (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B (tri F T T) F T T) (Base6.symm
  meet nest pullF (nest B F T T (tri F T T))))) (nest (tri B F T) T (tri F T T) T T)) (Base6.trans meet nest pullF
  (carry _ _ (tri B F T) T (Base6.symm meet nest pullF h)) (Base6.symm meet nest pullF (nest (tri B F T) F (tri F T T)
  F T))))) (Spine.Six.flip4FB carry pullF pullB meet nest eFTB (tri (tri B F T) F (tri F T T))))) (Base6.trans meet
  nest pullF (MetaClose.k1 carry pullF pullB meet nest T B (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest (tri B F T) F (tri F T T) T T) (Base6.trans meet nest pullF (carry _ _ (tri B F
  T) T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F T T T)) (Spine.Six.flip4FB carry pullF pullB
  meet nest eFTB F))) (Base6.symm meet nest pullF (nest (tri B F T) (tri F T T) T B T)))) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest B T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest B F T (tri F T T) T) (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest B F (Base6.trans meet nest pullF (Base6.symm meet nest pullF h)
  (Base6.symm meet nest pullF (nest F F T T F)))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
  nest B F (tri F F T) T F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
  pullB meet nest T F (Base6.exch_of carry pullF pullB meet nest eBFT T)) (Base6.glue_of carry pullF pullB meet nest F
  F (tri F T T) T F)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.symm meet nest
  pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBTF F))) (Base6.symm meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest F F (tri F B T) T T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  eTFB T))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F (tri F F T) T T) (MetaClose.k3
  carry pullF pullB meet nest T F (Spine.Six.flip4FB carry pullF pullB meet nest eFTB F)))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F (tri F T
  T) T B)) (carry _ _ T B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F T T T))
  (Spine.Six.flip4FB carry pullF pullB meet nest eFTB F)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest T (tri F T T) T B B)) (MetaClose.k1 carry pullF pullB meet nest B B (Base6.symm meet nest pullF h)))))))
  (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F (tri F T T) F) B B B T)
  (Base6.glue_of carry pullF pullB meet nest F (tri F T T) F B (tri B B T))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F (tri F T T) (Base6.trans meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eFBT T) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest B B B T T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F T T (tri B (tri B B T) T)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F F T) T B (tri B B T) T)))) (Base6.trans
  meet nest pullF (carry _ _ (tri F F T) T (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  eTBF T) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B F T)))) (Base6.trans meet nest
  pullF (nest F F T (tri B (tri B B F) T) T) (carry _ _ F T (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T B (tri B B F) T)) (carry _ _ F T (Base6.trans
  meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF F) (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest B B B F F))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F B (tri B B F)
  F T)) (MetaClose.k1 carry pullF pullB meet nest F T (Base6.exch_of carry pullF pullB meet nest eFBT F))))))))))
  (Base6.trans meet nest pullF (nest F (tri (tri B B (tri B T F)) F T) T T B) (carry _ _ F B (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T T (MetaClose.k1 carry pullF pullB
  meet nest F T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B T F)))) (Spine.Six.flip4FB
  carry pullF pullB meet nest eFTB (tri B (tri B B T) F))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
  pullB meet nest T B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B (tri B B T) F T T)
  (Base6.symm meet nest pullF (nest B B B T (tri F T T))))) (Base6.trans meet nest pullF (nest (tri B B B) T (tri F T
  T) T B) (carry _ _ (tri B B B) B (Base6.symm meet nest pullF h)))))))))))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F (tri (tri B B B) (tri F (tri F T T) F) B) B B B)
  (carry _ _ F B (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.symm meet nest
  pullF (nest (tri B B B) F (tri F T T) F B))) (Spine.Six.flip4FB carry pullF pullB meet nest eFBT (tri (tri B B B) F
  (tri F T T)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F (tri (tri (tri B B B) F (tri F T
  T)) B B) B T B)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T B (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F (tri (tri B B B)
  F (tri F T T)) B B B)) (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest F (tri B B B) F (tri F T T) B)) (Base6.symm meet nest pullF (nest (tri F (tri B B B) F) F T T
  B))))) (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF (tri (tri F (tri B B B) F) F
  T)) (MetaClose.k1 carry pullF pullB meet nest B F (nest (tri F (tri B B B) F) F T B B)))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (nest (tri F (tri B B B) F) (tri F T B) B B F) (carry _ _ (tri F (tri B B B) F) F
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF F)
  (Base6.glue_of carry pullF pullB meet nest F B B B F)) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB
  meet nest eFBT F) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B T F)))))) (Base6.trans
  meet nest pullF (nest F (tri B B B) F (tri B (tri B B T) F) F) (carry _ _ F F (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B B B) F B (tri B B T) F)) (carry _ _ (tri B
  B B) F (Base6.exch_of carry pullF pullB meet nest eFBT T)))))))) (nest F (tri (tri B B B) (tri B B (tri B T T)) F) F
  T B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ F B (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
  pullB meet nest F T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri B B B) B B (tri B T T) F))
  (Base6.n23 carry pullF pullB meet nest (tri (tri B B B) B B) B T T F))) (Base6.glue_of carry pullF pullB meet nest
  (tri (tri B B B) B B) B (tri T T F) F T)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest
  (tri B B B) B B B (tri (tri T T F) F T)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B
  B B (tri B B (tri (tri T T F) F T))) (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB
  eBTF eFTB meet nest (tri (tri T T F) F T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest
  F F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri T T
  F) F T)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F T (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T T F)) h)) (nest T (tri F T T) T F T))))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T (tri (tri F T T) T F) T)))) (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F T (tri (tri F T T) T F)) T))) (Base6.trans meet
  nest pullF (carry _ _ F T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT (tri (tri F T T) T F))) (MetaClose.k3
  carry pullF pullB meet nest B F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB
  meet nest eBTF F))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F B T) T T)))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T T (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eTFB T))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest T F (tri F F T) T T) (MetaClose.k3 carry pullF pullB meet nest T F (Spine.Six.flip4FB carry pullF pullB
  meet nest eFTB F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T F (tri F T T) T B)) (carry _ _ T B (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (nest F F T T T)) (Spine.Six.flip4FB carry pullF pullB meet nest eFTB F)))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest T (tri F T T) T B B)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
  pullB meet nest B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF h) (Base6.n23 carry pullF pullB meet
  nest F F T T F))) (Base6.glue_of carry pullF pullB meet nest F F (tri T T F) B B))))))) (Base6.trans meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eBFT (tri (tri T T F) B B)) (Base6.trans meet nest pullF (MetaClose.k3
  carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest F T (nest T T F B B)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T T (tri
  T F B) B))) (Base6.trans meet nest pullF (carry _ _ F B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
  meet nest eBTF B))) (Base6.n23 carry pullF pullB meet nest F B T (tri T T B) B)))) (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eTFB (tri T (tri T T B) B)))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T F (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T (tri T T B) B)) (carry _ _ F B
  (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB B) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T T B B))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest
  F T (tri T T B) B B)) (MetaClose.k1 carry pullF pullB meet nest B B (Base6.exch_of carry pullF pullB meet nest eFTB
  B))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F (tri T T (tri T B B)) B B)))
  (Base6.trans meet nest pullF (carry _ _ T B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F T T
  (tri T B B) B)) (Base6.n23 carry pullF pullB meet nest (tri F T T) T B B B))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest T (tri F T T) T (tri B B B) B)) (MetaClose.k1 carry pullF pullB meet nest (tri B B
  B) B (Base6.symm meet nest pullF h))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F (tri F
  (tri F T T) F) (tri B B B) B T)) (MetaClose.k1 carry pullF pullB meet nest B T (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F (tri F T T) F (tri B
  B B))) (MetaClose.k1 carry pullF pullB meet nest F (tri B B B) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.exch_of carry pullF pullB meet nest eBFT T)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest B F F F T)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF
  pullB meet nest eBFT B)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest (tri (tri B B F) F F) F B B B)) (nest (tri B B F) F F (tri F B B) B))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ (tri B B F) B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
  meet nest eTFB B))) (Base6.symm meet nest pullF (nest (tri B B F) T F (tri F F B) B))) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest (tri F F B) B (nest B B F T F)) (Base6.symm meet nest pullF (nest (tri B
  (tri B F T) F) F F B B)))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT (tri (tri B (tri B F T) F) F
  F))) (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eTFB (tri B (tri B F T) F))) (nest (tri B (tri B F T) F) T F F F))))
  (Base6.trans meet nest pullF (nest (tri B (tri B F T) F) (tri T F F) F B B) (Base6.trans meet nest pullF (carry _ _
  (tri B (tri B F T) F) B (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB T)))
  (Base6.symm meet nest pullF (nest (tri B (tri B F T) F) (tri T T F) F F B))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F B (Base6.symm meet nest pullF (nest (tri B
  (tri B F T) F) T T F F))) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB (tri (tri
  B (tri B F T) F) T T)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T F (Base6.glue_of carry
  pullF pullB meet nest B (tri B F T) F T T)) (nest B (tri B F T) (tri F T T) T F)) (Base6.trans meet nest pullF
  (carry _ _ B F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest
  B F T (tri F T T) T) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B F (Base6.symm meet
  nest pullF h)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F (tri F T T) F))))
  (Base6.trans meet nest pullF (carry _ _ B F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT T)) (Base6.symm meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest B F F F T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry
  pullF pullB meet nest eBFT B)) (nest B B F F F)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B
  B (tri B F F) F F)) (MetaClose.k1 carry pullF pullB meet nest F F (Base6.symm meet nest pullF (Base6.exch_of carry
  pullF pullB meet nest eTBF F))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B (tri T B (tri B
  B F)) F F F)) (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (carry _ _ B F (Base6.symm
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest T B B B F))) (Base6.symm meet nest pullF (nest B (tri T B
  B) B F F)))))))) (Base6.trans meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF
  pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest T) (tri B (tri T B B) B)) (MetaClose.k1 carry pullF pullB meet nest B
  B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
  pullB meet nest B B (nest B (tri T B B) B B B)) (nest B (tri (tri T B B) B B) B B B)) (Base6.trans meet nest pullF
  (carry _ _ B B (Base6.trans meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF
  pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest T) T) (nest (tri T T T) T T T T))) (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B (tri T T T) (tri T T T) T B) (MetaClose.k3 carry pullF pullB meet nest B
  (tri T T T) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest
  eFTB T)) (Base6.trans meet nest pullF (nest T F T T T) (Base6.symm meet nest pullF h))))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B T T T (tri F (tri F T T) F))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B T T) T F (tri F T T)
  F)) (MetaClose.k1 carry pullF pullB meet nest (tri F T T) F (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eBTF B)) (nest B B T T T))))) (Base6.trans meet nest pullF (Base6.n23
  carry pullF pullB meet nest (tri B (tri B T T) T) F T T F) (Base6.trans meet nest pullF (nest B (tri B T T) T F (tri
  T T F)) (carry _ _ B (tri T T F) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBTF
  B)))))))))))))) (Base6.symm meet nest pullF (nest F (tri B (tri (tri B B T) T T) (tri T T F)) B B B))) (Base6.trans
  meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (carry _ _ F B (Base6.n23 carry pullF pullB meet nest B (tri B B T) T T (tri T T
  F))) (Base6.symm meet nest pullF (nest F B (tri B B T) (tri T T (tri T T F)) B))) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest (tri T T (tri T T F)) B (Base6.exch_of carry pullF pullB meet nest eFBT
  T)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B T T) (tri T T (tri T T F)) B)
  (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (nest B T T (tri T T (tri T T F)) B)
  (Base6.trans meet nest pullF (carry _ _ B B (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest
  F)) (Base6.n23 carry pullF pullB meet nest B F F (tri F F (tri F F F)) B))))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF (tri F (tri
  F F (tri F F F)) B))) (MetaClose.k3 carry pullF pullB meet nest T B (MetaClose.k3 carry pullF pullB meet nest B B
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) B) (Base6.trans meet nest
  pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.n23 carry pullF pullB meet nest F F F F B)) (ThmEN.lapF
  carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest B)))))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest T B B B (tri B B (tri B B (tri B B B))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri B B B) B B (tri B B (tri B B B))))
  (MetaClose.k3 carry pullF pullB meet nest T (tri (tri B B B) B B) (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest B B B B B)))))))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri
  (tri B B B) B B) (tri B (tri B B B) B) B B) (MetaClose.k3 carry pullF pullB meet nest T (tri (tri B B B) B B)
  (Base6.glue_of carry pullF pullB meet nest B (tri B B B) B B B))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `T` on the two sides of `BFF` -/
theorem p13_FT_BFF (h : K (tri F (tri B F F) F) (tri T (tri B F F) T)) :
    K F T :=
  pullB (tri (tri T T T) T T) (tri T (tri T T T) (tri T T T)) _ _ (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F (tri
  (tri T T T) T T) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri T T T) T T T)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri (tri T T T) T
  T) T (tri (tri T T T) T T) T)) (carry _ _ F T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri T T T) T T T (tri (tri T T T) T T)) (Base6.glue_of
  carry pullF pullB meet nest T T T T (tri T T (tri (tri T T T) T T)))) (Base6.trans meet nest pullF (ThmEN.lapF carry
  pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri (tri T T T) T T)) (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest
  F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (nest T
  T T T T)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T (tri T T T) T))) (Base6.trans
  meet nest pullF (carry _ _ F T (Base6.exch_of carry pullF pullB meet nest eFTB T)) (Base6.n23 carry pullF pullB meet
  nest F T T (tri T B T) T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest eBFT (tri T (tri T B T) T))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest
  B F F F (tri T (tri T B T) T)))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri B F
  F) F (tri T (tri T B T) T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ F (tri T (tri T
  B T) T) h) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri T
  (tri B F F) T) T (tri T B T) T)) (carry _ _ F T (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri B F F) T T (tri T B T)) (MetaClose.k3
  carry pullF pullB meet nest T (tri B F F) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  eFTB T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri B
  F F) F T (tri T T T))) (Base6.trans meet nest pullF (carry _ _ T (tri T T T) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B)) (nest B B F F F))) (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri B (tri B F F) F) T T T))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (carry _ _ T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest B
  (tri B F F) F T T) (carry _ _ B T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry
  pullF pullB meet nest eBFT B)) (nest B B F F F)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
  nest B B (tri B F F) F T) (MetaClose.k3 carry pullF pullB meet nest B B (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B)))))) (Base6.n23 carry pullF pullB meet nest T B B (tri (tri B
  B F) F F) T)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T B (Base6.trans meet nest
  pullF (carry _ _ B T (nest B B F F F)) (Base6.n23 carry pullF pullB meet nest B B (tri B F F) F T))) (Base6.trans
  meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF (tri (tri B F F) F T)) (MetaClose.k3 carry pullF
  pullB meet nest B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  B F (tri B F F) F T)) (Base6.trans meet nest pullF (carry _ _ B T (Base6.trans meet nest pullF h (Base6.n23 carry
  pullF pullB meet nest T B F F T))) (Base6.symm meet nest pullF (nest B T B (tri F F T) T)))))))))))) (Base6.trans
  meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B (tri (tri B T B) (tri F F T) T) T) (Base6.trans meet
  nest pullF (MetaClose.k3 carry pullF pullB meet nest F B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB
  meet nest B (tri B T B) (tri F F T) T T) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B
  (tri B T B) (Spine.Six.flip4FB carry pullF pullB meet nest eFTB F)) (Base6.n23 carry pullF pullB meet nest B B T B
  (tri (tri F T T) T B))))) (Base6.exch_of carry pullF pullB meet nest eFBT (tri T B (tri (tri F T T) T B))))))))))
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B (tri B T (tri T B (tri (tri F T T) T B)))
  T) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F B (Base6.n23 carry pullF pullB meet nest
  B B T (tri T B (tri (tri F T T) T B)) T)) (Base6.exch_of carry pullF pullB meet nest eFBT (tri T (tri T B (tri (tri
  F T T) T B)) T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet
  nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest B T T (tri T B (tri (tri F T T) T B)) T)) (carry _ _ B T (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest eFTB (tri (tri F T T) T B))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest
  F T T T (tri (tri F T T) T B)))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri F T T)
  T (nest F T T T B)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
  nest (tri F T T) T F (tri T T T) B)) (MetaClose.k1 carry pullF pullB meet nest (tri T T T) B (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBTF F)) (nest F B T T T))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F (tri B T T) T (tri T T T) B) (carry _ _ F B
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B T T) T T
  T T)) (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest T) B)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri (tri B F F) F F) F F
  B) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F (tri B F F) F F (tri F F B))) (MetaClose.k1
  carry pullF pullB meet nest F (tri F F B) h))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
  nest B (tri T (tri B F F) T) F (tri F F B) T) (Base6.n23 carry pullF pullB meet nest B T (tri B F F) T (tri F (tri F
  F B) T))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT
  (tri (tri B F F) T (tri F (tri F F B) T)))) (MetaClose.k3 carry pullF pullB meet nest F B (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B
  F F) T (tri F (tri F F B) T))) (MetaClose.k1 carry pullF pullB meet nest T (tri F (tri F F B) T) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF F)) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T B B B F)) (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eTBF T)))))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest (tri T T B) B B T (tri F (tri F F B) T)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest T T B B (tri B T (tri F (tri F F B) T))) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  eFBT (tri F (tri F F B) T))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F B (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B
  F (tri F F B) T)) (carry _ _ B T (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT B)
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T B))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest B F (tri F F T) B T)) (MetaClose.k1 carry pullF pullB meet nest B T (Base6.exch_of
  carry pullF pullB meet nest eBFT T))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B (tri
  F F (tri F T T)) B T)))) (Base6.trans meet nest pullF (carry _ _ F T (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest B F F (tri F T T) B)) (Base6.n23 carry pullF pullB meet nest (tri B F F) F T T B))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (nest F (tri B F F) F (tri T T B) T)) (MetaClose.k1 carry pullF pullB
  meet nest (tri T T B) T h))))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest F B T T (tri (tri T (tri B F F) T) (tri T T B) T))) (MetaClose.k3
  carry pullF pullB meet nest (tri F B T) T (Base6.glue_of carry pullF pullB meet nest T (tri B F F) T (tri T T B)
  T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F B T)
  T T (tri B F F) (tri T (tri T T B) T))) (MetaClose.k1 carry pullF pullB meet nest (tri B F F) (tri T (tri T T B) T)
  (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBTF F) (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest F T T T F) (Base6.exch_of carry pullF pullB meet nest eFTB F))))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest (tri T T (tri T B F)) (tri B F F) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
  nest T T T B T) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB T)))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (nest (tri T T (tri T B F)) B F F (tri F T (tri T T T)))) (Base6.symm meet
  nest pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri T T (tri T B F)) B F) F F T (tri T T T)))))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T (tri T T T) (Spine.Six.flip4FB carry pullF
  pullB meet nest eBFT (tri T T (tri T B F)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of
  carry pullF pullB meet nest (tri (tri (tri T T (tri T B F)) F F) F T) T T T T)) (MetaClose.k1 carry pullF pullB meet
  nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest
  eFTB (tri (tri T T (tri T B F)) F F)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T B
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T T (nest T T (tri T B F) F F)) (nest T (tri
  T (tri T B F) F) F T T))) (nest T (tri (tri T (tri T B F) F) F T) T T B))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (carry _ _ T B (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFTB (tri
  T (tri T B F) F)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T B (Base6.trans meet nest
  pullF (nest T (tri T B F) F T T) (Base6.trans meet nest pullF (carry _ _ T T (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest T B F F T) (Base6.symm meet nest pullF h)) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest F B F F F)) (Spine.Six.flip4FB carry pullF pullB meet nest eBFT F)))) (Base6.symm
  meet nest pullF (nest T (tri F F F) F T T))))) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet
  nest eFTB (tri T (tri F F F) F)))))) (Base6.symm meet nest pullF (nest T (tri (tri T (tri F F F) F) F T) T T B)))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T B (Base6.symm meet nest pullF (nest T (tri
  T (tri F F F) F) F T T))) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFTB (tri T
  (tri T (tri F F F) F) F)))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri (tri T (tri T
  (tri F F F) F) F) F T) T T T T) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri T (tri
  T (tri F F F) F) F) F T (tri T T T) T) (Base6.glue_of carry pullF pullB meet nest T (tri T (tri F F F) F) F F (tri T
  (tri T T T) T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T
  T (tri F F F) F (tri F F (tri T (tri T T T) T))) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet
  nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F (tri F F (tri T (tri T T T) T))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri T
  (tri T T T) T))) (MetaClose.k3 carry pullF pullB meet nest T T (MetaClose.k3 carry pullF pullB meet nest T T
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T T (tri T T
  T) T)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T T T) T T T T) (nest T T T T (tri T
  T T)))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T
  T (tri T T (tri T (tri T T T) (tri T T T))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T
  (tri T T T) T T (tri T (tri T T T) (tri T T T)))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `T` on the two sides of `BBF` -/
theorem p13_FT_BBF (h : K (tri F (tri B B F) F) (tri T (tri B B F) T)) :
    K F T :=
  pullB (tri B (tri B B B) (tri B B B)) (tri B (tri B B B) (tri (tri B B B) B B)) _ _ (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri B (tri B B B) (tri B B B)) B (tri B B B)
  (tri (tri B B B) B B))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri (tri B (tri B B B)
  (tri B B B)) B (tri B B B)) (tri B B B) B B))) (Base6.trans meet nest pullF (carry _ _ F B (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (nest (tri (tri B (tri B B B) (tri B B B)) B (tri B B B)) B B B B)) (MetaClose.k1 carry pullF pullB meet nest
  B B (MetaClose.k1 carry pullF pullB meet nest B B (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
  nest (tri B (tri B B B) (tri B B B)) B B B B))))) (Base6.trans meet nest pullF (Spine.Six.flip6FB carry pullF pullB
  meet nest (ThmEN.lapF carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest T) (tri (tri B (tri B B B) (tri B B
  B)) B B)) (MetaClose.k1 carry pullF pullB meet nest T T (nest (tri (tri B (tri B B B) (tri B B B)) B B) T T T T))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri (tri B (tri B B B) (tri B B B)) B B) (tri T T
  T) T T T) (MetaClose.k1 carry pullF pullB meet nest (tri (tri T T T) T T) T (MetaClose.k1 carry pullF pullB meet
  nest B B (Base6.symm meet nest pullF (nest B B B B (tri B B B)))))) (Base6.trans meet nest pullF (nest (tri (tri B B
  B) B (tri B B B)) B B (tri (tri T T T) T T) T) (nest (tri B B B) B (tri B B B) (tri B B (tri (tri T T T) T T)) T))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ (tri B B B) T
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B B (tri B B (tri (tri T T T) T T)))
  (ThmEN.lapF carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest (tri (tri T T T) T T)))) (Base6.symm meet nest
  pullF (nest (tri B B B) T T (tri T T (tri T T (tri (tri T T T) T T))) T))) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest (tri T T (tri T T (tri (tri T T T) T T))) T (nest B B B T T)) (Base6.symm
  meet nest pullF (nest (tri B (tri B B T) T) T T (tri T T (tri (tri T T T) T T)) T)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri (tri B (tri B B T) T) T T) T T (tri (tri T T T)
  T T) T)) (Base6.symm meet nest pullF (nest (tri (tri (tri B (tri B B T) T) T T) T T) (tri T T T) T T T)))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri (tri (tri B (tri B B T) T) T T)
  T T) T T T T)) (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT
  eTBF meet nest T) (tri (tri B (tri B B T) T) T T))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB
  meet nest F F (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (MetaClose.k1 carry pullF
  pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
  nest T T (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B T T) (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eFBT T)))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest F B (tri B B T) T T) (MetaClose.k3 carry pullF pullB meet nest F B (Spine.Six.flip4FB carry pullF pullB
  meet nest eBTF B)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  F B (tri B T T) T F)) (Base6.trans meet nest pullF (carry _ _ F F (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (nest B B T T T)) (Spine.Six.flip4FB carry pullF pullB meet nest eBTF B))) (Base6.symm meet nest pullF (nest F
  (tri B T T) T F F))))))) (Base6.trans meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF
  carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest T) (tri F (tri B T T) T)) (MetaClose.k1 carry pullF pullB
  meet nest B B (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest
  pullF (nest F (tri B T T) T B B) (Base6.trans meet nest pullF (carry _ _ F B (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eFTB B))) (Base6.symm meet nest pullF (nest F (tri B F T) T T B)))))
  (Spine.Six.flip4FB carry pullF pullB meet nest eTBF (tri F (tri B F T) T))))))) (nest (tri (tri (tri F (tri B F T)
  T) B B) B F) B B F F))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest (tri (tri F (tri B F T) T) B B) B F (tri B B F) F) (MetaClose.k3 carry pullF pullB meet nest (tri (tri F
  (tri B F T) T) B B) B h)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest (tri (tri F (tri B F T) T) B B) B T (tri B B F) T)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
  pullB meet nest (tri B B F) T (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT (tri F
  (tri B F T) T)))) (Base6.symm meet nest pullF (nest (tri (tri (tri F (tri B F T) T) F B) B B) B B F T)))))))
  (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFTB (tri (tri (tri (tri F (tri B F T)
  T) F B) B B) B B)) (MetaClose.k1 carry pullF pullB meet nest T B (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (MetaClose.k1 carry pullF pullB meet nest T T (nest (tri (tri F (tri B F T) T) F B) B B B B)) (Base6.trans
  meet nest pullF (nest (tri (tri F (tri B F T) T) F B) (tri B B B) B T T) (carry _ _ (tri (tri F (tri B F T) T) F B)
  T (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT B))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri (tri F (tri B F T) T) F B) (tri B F B) B B
  T)) (MetaClose.k1 carry pullF pullB meet nest B T (Base6.symm meet nest pullF (nest (tri (tri F (tri B F T) T) F B)
  B F B B)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest
  eFBT (tri (tri (tri F (tri B F T) T) F B) B F))) (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F B (Base6.glue_of carry pullF
  pullB meet nest (tri F (tri B F T) T) F B B F)) (nest (tri F (tri B F T) T) F (tri B B F) F B)) (Base6.trans meet
  nest pullF (carry _ _ (tri F (tri B F T) T) B h) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri
  F (tri B F T) T) T (tri B B F) T B)) (MetaClose.k1 carry pullF pullB meet nest T B (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F (tri B F T) T T (tri B B F)) (carry _ _ F (tri B B
  F) (Spine.Six.flip4FB carry pullF pullB meet nest eFTB B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest F (tri B T T) T B (tri B B F))) (MetaClose.k1 carry pullF pullB meet nest B (tri B B F) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest F B T T T)) (Spine.Six.flip4FB carry pullF pullB meet nest eBTF F)))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F T T) T F
  B (tri B B F)) (MetaClose.k3 carry pullF pullB meet nest (tri F T T) T (Base6.exch_of carry pullF pullB meet nest
  eFBT F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F
  T T) T B B (tri B T F))) (MetaClose.k1 carry pullF pullB meet nest B (tri B T F) (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eFTB F))))))))))))))))))))) (Base6.symm meet nest pullF (nest F (tri
  (tri (tri (tri (tri F F T) T T) B (tri B T F)) T B) B B) T B B)))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F (tri (tri (tri (tri F F T) T T) B (tri B T F)) T B)
  B B T)) (MetaClose.k1 carry pullF pullB meet nest B T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest
  F (tri (tri (tri F F T) T T) B (tri B T F)) T B B)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB
  meet nest B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F (tri (tri F F T) T T) B (tri B T F)
  T)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri B T F) T (Base6.trans meet nest
  pullF (carry _ _ F B (nest F F T T T)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F (tri F T
  T) T B)) (MetaClose.k1 carry pullF pullB meet nest T B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
  meet nest eBFT T)))))) (Base6.symm meet nest pullF (nest (tri (tri B F (tri F F T)) T B) B T F T))))) (nest (tri
  (tri (tri B F (tri F F T)) T B) B T) F T B B))))) (Base6.trans meet nest pullF (nest (tri (tri (tri B F (tri F F T))
  T B) B T) (tri F T B) B B T) (carry _ _ (tri (tri (tri B F (tri F F T)) T B) B T) T (Spine.Six.flip4FB carry pullF
  pullB meet nest eTBF F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest (tri (tri (tri B F (tri F F T)) T B) B T) (tri F B B) B F T)) (MetaClose.k1 carry pullF pullB meet nest F T
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest (tri (tri (tri B F (tri F F T)) T B) B T) F B B B)) (Base6.trans meet nest pullF (Spine.Six.flip4FB carry
  pullF pullB meet nest eFBT (tri (tri (tri B F (tri F F T)) T B) B T)) (MetaClose.k1 carry pullF pullB meet nest B T
  (nest (tri (tri B F (tri F F T)) T B) B T B B)))) (Base6.trans meet nest pullF (nest (tri (tri B F (tri F F T)) T B)
  (tri B T B) B B T) (Base6.trans meet nest pullF (carry _ _ (tri (tri B F (tri F F T)) T B) T (Spine.Six.flip4FB
  carry pullF pullB meet nest eTBF B)) (Base6.symm meet nest pullF (nest (tri (tri B F (tri F F T)) T B) (tri B B B) B
  F T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F T
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri (tri B F (tri F F T)) T B) B B B B))
  (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF (tri B F (tri F F T))) (Base6.glue_of carry
  pullF pullB meet nest (tri B F (tri F F T)) B B B F)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB
  meet nest B (tri B B F) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B F F F T)))
  (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B F F) F T B (tri B B F)) (MetaClose.k3
  carry pullF pullB meet nest (tri B F F) F (Base6.exch_of carry pullF pullB meet nest eTBF F))))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri
  B F F) F B B (tri B F F))) (MetaClose.k1 carry pullF pullB meet nest B (tri B F F) (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eTFB B)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest (tri (tri B T F) F F) B B F F)) (Base6.trans meet nest pullF (Base6.glue_of
  carry pullF pullB meet nest (tri B T F) F F (tri B B F) F) (MetaClose.k3 carry pullF pullB meet nest (tri B T F) F
  h)))))))) (Base6.trans meet nest pullF (nest (tri (tri B T F) F (tri T (tri B B F) T)) B B F T) (MetaClose.k1 carry
  pullF pullB meet nest (tri B B F) T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B T F) F
  T (tri B B F) T))))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B T F) (tri F T
  (tri B B F)) T (tri B B F) T) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri B T F)
  (tri F T (tri B B F)) (Base6.symm meet nest pullF h)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest (tri B T F) (tri F T (tri B B F)) F (tri B B F) F)))))))) (Base6.trans meet nest pullF (nest (tri (tri B T
  F) (tri F T (tri B B F)) F) (tri B B F) F F T) (Base6.trans meet nest pullF (carry _ _ (tri (tri B T F) (tri F T
  (tri B B F)) F) T (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B) (Base6.trans
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest B F F F T) (Base6.exch_of carry pullF pullB meet nest
  eBFT T)))) (Base6.symm meet nest pullF (nest (tri (tri B T F) (tri F T (tri B B F)) F) F F (tri F T T) T)))))))
  (nest (tri (tri (tri B T F) (tri F T (tri B B F)) F) F F) (tri F T T) T B B)) (Base6.trans meet nest pullF (carry _
  _ (tri (tri (tri B T F) (tri F T (tri B B F)) F) F F) B (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF
  pullB meet nest eFTB F))) (Base6.symm meet nest pullF (nest (tri (tri (tri B T F) (tri F T (tri B B F)) F) F F) (tri
  F F T) T T B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest T B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri (tri (tri B T F) (tri F T (tri B
  B F)) F) F F) F F T T)) (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans
  meet nest pullF (carry _ _ (tri B T F) F (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F T
  B B F))) (Base6.symm meet nest pullF (nest (tri B T F) (tri F T B) B F F))))) (Spine.Six.flip6FB carry pullF pullB
  meet nest (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest T) (tri (tri B T F) (tri F T B) B)))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (MetaClose.k1 carry pullF pullB meet nest
  B B (Base6.trans meet nest pullF (nest (tri B T F) (tri F T B) B B B) (carry _ _ (tri B T F) B (Spine.Six.flip4FB
  carry pullF pullB meet nest eTBF F))))) (nest (tri (tri B T F) (tri (tri F B B) B F) B) B B B B))))) (Base6.trans
  meet nest pullF (nest (tri (tri B T F) (tri (tri F B B) B F) B) (tri B B B) B T T) (Base6.trans meet nest pullF
  (carry _ _ (tri (tri B T F) (tri (tri F B B) B F) B) T (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF
  pullB meet nest eFBT B))) (Base6.symm meet nest pullF (nest (tri (tri B T F) (tri (tri F B B) B F) B) (tri B F B) B
  B T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B T
  (Base6.symm meet nest pullF (nest (tri (tri B T F) (tri (tri F B B) B F) B) B F B B))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT (tri (tri (tri B T F) (tri (tri F B
  B) B F) B) B F))) (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (MetaClose.k1 carry pullF pullB meet nest F B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest (tri B T F) (tri (tri F B B) B F) B B F) (Base6.symm meet nest pullF (nest (tri B T F) (tri F B B) B F
  (tri B B F))))) (nest (tri (tri B T F) (tri F B B) B) F (tri B B F) F B)) (Base6.trans meet nest pullF (carry _ _
  (tri (tri B T F) (tri F B B) B) B h) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri (tri B T F)
  (tri F B B) B) T (tri B B F) T B)) (MetaClose.k1 carry pullF pullB meet nest T B (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest (tri B T F) (tri F B B) B T (tri B B F)) (carry _ _ (tri B T F) (tri B B F)
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT F)))) (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest (tri B T F) (tri F F B) B B (tri B B F)) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest (tri B T F) F F B (tri B B (tri B B F)))) (MetaClose.k1 carry pullF pullB meet
  nest B (tri B B (tri B B F)) (Spine.Six.flip4FB carry pullF pullB meet nest eTFB B)))))))))))) (Base6.trans meet
  nest pullF (nest (tri (tri (tri B F F) F B) B (tri B B (tri B B F))) T B B B) (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri (tri B F F) F B) B (tri B B (tri B B F)) (tri T B B) B)
  (Base6.glue_of carry pullF pullB meet nest (tri B F F) F B B (tri (tri B B (tri B B F)) (tri T B B) B))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest (tri B F F) F (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B
  (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B B F) (tri T B B) B) (MetaClose.k3
  carry pullF pullB meet nest B B (Base6.glue_of carry pullF pullB meet nest B B F (tri T B B) B)))) (ThmEN.lapF carry
  pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest (tri F (tri T B B) B)))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B F F) F T T (tri T T (tri T T (tri F
  (tri T B B) B))))) (MetaClose.k1 carry pullF pullB meet nest T (tri T T (tri T T (tri F (tri T B B) B))) (Base6.symm
  meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B))))) (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri B B F) F F T (tri T T (tri T T (tri F (tri T B B) B)))) (Base6.trans
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B F F (tri F T (tri T T (tri T T (tri F (tri T B B)
  B))))) (MetaClose.k3 carry pullF pullB meet nest B B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
  meet nest eBFT (tri T T (tri T T (tri F (tri T B B) B))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF (tri F F (tri T T (tri T T (tri F
  (tri T B B) B)))))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T B (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest
  T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F T B B B)) (Spine.Six.flip4FB carry pullF pullB meet
  nest eTBF F))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri F B B) B F)))
  (Base6.trans meet nest pullF (carry _ _ T F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (nest T F B B B)) (Spine.Six.flip4FB carry pullF pullB meet nest eFBT T)) (Base6.trans meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest T B B B T) (Base6.exch_of carry pullF pullB meet nest eTBF T))))
  (Base6.n23 carry pullF pullB meet nest T B B (tri B F T) F)))) (Base6.symm meet nest pullF (Base6.exch_of carry
  pullF pullB meet nest eFTB (tri B (tri B F T) F))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest F F F T (tri T T (tri B (tri B F T) F)))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  B B F (tri F F T) (tri T T (tri B (tri B F T) F))))) (Base6.trans meet nest pullF (carry _ _ B (tri T T (tri B (tri
  B F T) F)) (Base6.exch_of carry pullF pullB meet nest eBFT T)) (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest B F F (tri F T T) (tri T T (tri B (tri B F T) F))) (MetaClose.k3 carry pullF pullB meet nest B F
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F T T (tri T T (tri B (tri B F T) F))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F F T) T T
  T (tri B (tri B F T) F))) (MetaClose.k1 carry pullF pullB meet nest T (tri B (tri B F T) F) (Base6.trans meet nest
  pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFTB F) (Base6.trans meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest F T T T B) (Base6.exch_of carry pullF pullB meet nest eFTB B))))))))))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T B B F (tri (tri T T (tri T B B)) T (tri B (tri B F T) F)))))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri B B F) (tri T T (tri T
  B B)) T (tri B (tri B F T) F))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T (tri B (tri
  B F T) F) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri
  B B F) T T (tri T B B))) (MetaClose.k1 carry pullF pullB meet nest T (tri T B B) (Base6.symm meet nest pullF h))))
  (MetaClose.k3 carry pullF pullB meet nest (tri (tri F (tri B B F) F) T (tri T B B)) T (Base6.symm meet nest pullF
  (nest B B F T F))))))))) (nest (tri (tri F (tri B B F) F) T (tri T B B)) T (tri (tri B B F) T F) T B)) (Base6.trans
  meet nest pullF (carry _ _ (tri (tri F (tri B B F) F) T (tri T B B)) B (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T (tri B B F) T F T)) (MetaClose.k1
  carry pullF pullB meet nest F T (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF (nest F (tri B B F) F
  F T) (carry _ _ F T (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B) (Base6.trans
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest B F F F T) (Base6.exch_of carry pullF pullB meet nest
  eBFT T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F
  (tri F T T) T) (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (nest F F T T T)) (Spine.Six.flip4FB carry pullF pullB meet nest eFTB F)))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F T T) T B)) (MetaClose.k1 carry
  pullF pullB meet nest T B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT T)))))))
  (Base6.symm meet nest pullF (nest (tri (tri F (tri B B F) F) T (tri T B B)) (tri B F (tri F F T)) T B B))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri
  (tri F (tri B B F) F) T (tri T B B)) B F (tri F F T) T)) (MetaClose.k1 carry pullF pullB meet nest (tri F F T) T
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F (tri B B
  F) F) T (tri T B B) B F) (MetaClose.k3 carry pullF pullB meet nest (tri F (tri B B F) F) T (Base6.symm meet nest
  pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF T)))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest (tri F (tri B B F) F) T (tri T T B) B B)) (MetaClose.k1 carry pullF
  pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet
  nest F (tri B B F) F T (tri T T B)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F (tri B
  B F) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB B) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T T B B)))) (Base6.symm meet nest pullF (nest F B B F (tri T (tri T T B)
  B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest (tri F B B) F T (tri T T B) B)) (carry _ _ (tri F B B) B (Base6.exch_of carry pullF pullB meet nest
  eFTB B))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F B B) T T (tri T B B) B)
  (MetaClose.k3 carry pullF pullB meet nest (tri F B B) T (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest T T B B B)) (Spine.Six.flip4FB carry pullF pullB meet nest eTBF T))))))))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest (tri (tri (tri F B B) T (tri (tri T B B) B F)) B B) F F T T)) (MetaClose.k1 carry
  pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri (tri F B B) T (tri
  (tri T B B) B F)) B B F F) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri B B F) F
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F B B) T (tri T B B) B F))) (Base6.glue_of
  carry pullF pullB meet nest (tri F B B) (tri T (tri T B B) B) F (tri B B F) F))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri F B B) (tri T (tri T B B) B) h)
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F B B) (tri T (tri T B B) B) T (tri B B F)
  T))) (Base6.trans meet nest pullF (carry _ _ (tri F B B) T (Base6.trans meet nest pullF (nest T (tri T B B) B T (tri
  B B F)) (Base6.trans meet nest pullF (carry _ _ T (tri B B F) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry
  pullF pullB meet nest eFBT T))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri (tri T
  F B) B B) B B F))))) (Base6.symm meet nest pullF (nest (tri F B B) (tri T (tri (tri T F B) B B) B) B F T))))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFTB (tri
  (tri F B B) (tri T (tri (tri T F B) B B) B) B)) (MetaClose.k1 carry pullF pullB meet nest T B (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri F B B) (tri
  T (tri (tri T F B) B B) B) B T T) (carry _ _ (tri F B B) T (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
  pullB meet nest B T (Base6.symm meet nest pullF (nest T (tri T F B) B B B))) (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eFBT (tri T (tri T F B) B)))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest (tri F B B) (tri (tri T (tri T F B) B) F B) B B T)) (MetaClose.k1 carry pullF
  pullB meet nest B T (Base6.symm meet nest pullF (nest (tri F B B) (tri T (tri T F B) B) F B B))))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest
  eFBT (tri (tri F B B) (tri T (tri T F B) B) F))) (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F B (Base6.trans meet nest pullF
  (carry _ _ (tri F B B) F (Base6.symm meet nest pullF (nest T T F B B))) (Base6.trans meet nest pullF (Base6.n23
  carry pullF pullB meet nest (tri F B B) (tri T T F) B B F) (Base6.symm meet nest pullF (nest (tri F B B) T T F (tri
  B B F)))))) (nest (tri (tri F B B) T T) F (tri B B F) F B)) (Base6.trans meet nest pullF (carry _ _ (tri (tri F B B)
  T T) B (Base6.trans meet nest pullF h (Base6.symm meet nest pullF (nest T B B F T)))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest (tri (tri F B B) T T) (tri T B B) F T B)) (MetaClose.k1 carry pullF pullB meet
  nest T B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri F B B) T T (tri T B B) F) (carry _ _
  (tri F B B) F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of
  carry pullF pullB meet nest eFTB B)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F T T T
  B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFTB
  F)) (Base6.glue_of carry pullF pullB meet nest F F T T T))))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (nest (tri F B B) F F (tri T T T) F)) (MetaClose.k1 carry pullF pullB meet nest (tri T T T) F (Base6.trans
  meet nest pullF (nest F B B F F) h)))))))))) (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet
  nest eTBF (tri (tri T (tri B B F) T) (tri T T T) F)) (MetaClose.k1 carry pullF pullB meet nest B F (Base6.trans meet
  nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.symm meet nest pullF (nest (tri T (tri B B F) T) T T
  T F))) (nest (tri (tri T (tri B B F) T) T T) T F B B)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest (tri (tri T (tri B B F) T) T T) (tri T F B) B B F) (carry _ _ (tri (tri T (tri B
  B F) T) T T) F (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT T) (Base6.trans meet
  nest pullF (Base6.glue_of carry pullF pullB meet nest T B B B T) (Base6.exch_of carry pullF pullB meet nest eTBF
  T))))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri T (tri B B F) T) T T (tri B B
  (tri B F T)) F) (Base6.glue_of carry pullF pullB meet nest T (tri B B F) T T (tri T (tri B B (tri B F T)) F))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T (tri B B F)
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.n23 carry pullF pullB meet nest T
  B B (tri B F T) F)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest eFTB (tri B (tri B F T) F))) (MetaClose.k3 carry pullF pullB meet nest F T (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.symm meet nest pullF (nest B B F T
  F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri B B F)
  T F)) (carry _ _ T F (Base6.symm meet nest pullF h)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T F (tri B B F) F F) (MetaClose.k3 carry pullF pullB meet nest T F
  (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T F (tri B F F) F T)) (carry _ _ T T (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (nest F B F F F)) (Spine.Six.flip4FB carry pullF pullB meet nest eBFT F)))))))))) (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest T (tri B B F) F T (tri T (tri (tri F F F) F T) T)))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri (tri B B F) F T) T
  (tri (tri F F F) F T) T)) (Base6.symm meet nest pullF (nest (tri T (tri (tri B B F) F T) T) (tri F F F) F T
  T)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest
  eFTB (tri (tri T (tri (tri B B F) F T) T) (tri F F F) F))) (nest (tri (tri T (tri (tri B B F) F T) T) (tri F F F) F)
  F T T T))))) (nest (tri (tri T (tri (tri B B F) F T) T) (tri F F F) F) (tri F T T) T B B)) (Base6.trans meet nest
  pullF (carry _ _ (tri (tri T (tri (tri B B F) F T) T) (tri F F F) F) B (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eFTB F))) (MetaClose.k1 carry pullF pullB meet nest (tri (tri F F T)
  T T) B (Base6.symm meet nest pullF (nest (tri T (tri (tri B B F) F T) T) F F F F))))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest (tri (tri (tri T (tri (tri B B F) F T) T) F F) F F) (tri F F T) T T B)) (MetaClose.k1 carry pullF pullB meet
  nest T B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest (tri (tri (tri T (tri (tri B B F) F T) T) F F) F F) F F T T)) (MetaClose.k1 carry pullF pullB meet
  nest T T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest
  (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest T) (tri T (tri (tri B B F) F T) T)))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri (tri B B F) F T) T T T) (Base6.n23 carry pullF
  pullB meet nest T (tri B B F) F T (tri T T T))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet
  nest T (tri B B F) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB T) (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest T T T B T)))) (Base6.symm meet nest pullF (nest T B B F (tri T
  (tri T T B) T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest (tri T B B) F T (tri T T B) T)) (carry _ _ (tri T B B) T (Base6.trans meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eFTB B) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest T T T B B))))) (Base6.trans meet nest pullF (nest T B B (tri T (tri T T B) B) T) (carry _ _ T T (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B
  T (tri T T B) B)) (carry _ _ B B (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF B)
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T F B))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest B T (tri T T F) B B)) (MetaClose.k1 carry pullF pullB meet nest B B (Base6.exch_of
  carry pullF pullB meet nest eBTF F))))))))) (nest T (tri (tri T T (tri T F F)) B B) T T T))) (nest T (tri (tri (tri
  T T (tri T F F)) B B) T T) T T T))))) (Base6.trans meet nest pullF (nest T (tri (tri (tri (tri T T (tri T F F)) B B)
  T T) T T) T T T) (carry _ _ T T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry
  pullF pullB meet nest (ThmEN.lapF carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest T) (tri (tri T T (tri T
  F F)) B B))) (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest
  T) (tri T T (tri T F F)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest
  pullF (nest T T (tri T F F) F F) (Base6.trans meet nest pullF (carry _ _ T F (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T T F F F)) (Spine.Six.flip4FB carry pullF pullB meet
  nest eTFB T)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F F F B) (Base6.exch_of
  carry pullF pullB meet nest eTFB B)))) (Base6.symm meet nest pullF (nest T F F (tri F B B) F))))) (nest (tri T F F)
  (tri F B B) F F F)) (Base6.trans meet nest pullF (carry _ _ (tri T F F) F (Base6.trans meet nest pullF (nest F B B F
  F) h)) (Base6.symm meet nest pullF (nest (tri T F F) T (tri B B F) T F))))) (Spine.Six.flip4FB carry pullF pullB
  meet nest eTFB (tri (tri T F F) T (tri B B F)))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest T (tri (tri (tri (tri T F F) T (tri B B F)) F F) F B) B B T)) (MetaClose.k1 carry
  pullF pullB meet nest B T (Base6.symm meet nest pullF (nest T (tri (tri (tri T F F) T (tri B B F)) F F) F B B))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT (tri T
  (tri (tri (tri T F F) T (tri B B F)) F F) F))) (nest (tri T (tri (tri (tri T F F) T (tri B B F)) F F) F) F B B
  B)))))) (Base6.trans meet nest pullF (nest (tri T (tri (tri (tri T F F) T (tri B B F)) F F) F) (tri F B B) B T B)
  (carry _ _ (tri T (tri (tri (tri T F F) T (tri B B F)) F F) F) B (Base6.symm meet nest pullF (Spine.Six.flip4FB
  carry pullF pullB meet nest eFBT F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1
  carry pullF pullB meet nest (tri (tri F F B) B B) B (Base6.symm meet nest pullF (nest T (tri (tri T F F) T (tri B B
  F)) F F F))) (Base6.symm meet nest pullF (nest (tri (tri T (tri (tri T F F) T (tri B B F)) F) F F) (tri F F B) B B
  B))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest (tri (tri T (tri (tri T F F) T (tri B B F)) F) F F) F F B B)) (Base6.trans meet
  nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest F F (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest T (tri T F F) T (tri B B F) F)) (Base6.symm meet nest pullF (nest (tri T
  (tri T F F) T) B B F F))))) (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF eFBT
  eBFT eTFB eBTF eFTB meet nest T) (tri (tri T (tri T F F) T) B B))) (Base6.trans meet nest pullF (MetaClose.k1 carry
  pullF pullB meet nest B B (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri T (tri T F F) T) B B B B) (Base6.trans meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest T (tri T F F) T B (tri B B B)) (MetaClose.k3 carry pullF pullB meet
  nest T (tri T F F) (Base6.exch_of carry pullF pullB meet nest eTBF B))))) (nest T (tri T F F) (tri B B (tri B F B))
  B B))) (nest T (tri (tri T F F) (tri B B (tri B F B)) B) B B B)))) (nest T (tri (tri (tri T F F) (tri B B (tri B F
  B)) B) B B) B B B)))) (nest T (tri (tri (tri (tri T F F) (tri B B (tri B F B)) B) B B) B B) B B B)))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T B (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF
  eFBT eBFT eTFB eBTF eFTB meet nest T) (tri (tri T F F) (tri B B (tri B F B)) B))) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
  pullB meet nest F F (Base6.symm meet nest pullF (nest (tri T F F) B B (tri B F B) B))) (Base6.trans meet nest pullF
  (nest (tri (tri T F F) B B) (tri B F B) B F F) (carry _ _ (tri (tri T F F) B B) F (Base6.glue_of carry pullF pullB
  meet nest B F B B F))))) (nest (tri (tri T F F) B B) (tri B F (tri B B F)) F F F)) (Base6.trans meet nest pullF
  (carry _ _ (tri (tri T F F) B B) F (Base6.trans meet nest pullF (nest B F (tri B B F) F F) (carry _ _ B F h))) (nest
  (tri T F F) B B (tri B (tri T (tri B B F) T) F) F))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (carry _ _ (tri T F F) F (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (Base6.n23 carry
  pullF pullB meet nest B T (tri B B F) T F)) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  eFBT (tri (tri B B F) T F))))) (Base6.glue_of carry pullF pullB meet nest T F F (tri F B (tri B B (tri (tri B B F) T
  F))) F)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T F (Base6.n23 carry pullF pullB
  meet nest F F B (tri B B (tri (tri B B F) T F)) F)) (Base6.exch_of carry pullF pullB meet nest eTFB (tri B (tri B B
  (tri (tri B B F) T F)) F)))))) (nest F F (tri F B (tri B (tri B B (tri (tri B B F) T F)) F)) F F)))) (Base6.symm
  meet nest pullF (nest T F (tri F (tri F B (tri B (tri B B (tri (tri B B F) T F)) F)) F) F B))) (Base6.trans meet
  nest pullF (MetaClose.k1 carry pullF pullB meet nest F B (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T F (Base6.n23 carry pullF pullB meet nest F
  F B (tri B (tri B B (tri (tri B B F) T F)) F) F)) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest eTFB (tri B (tri B (tri B B (tri (tri B B F) T F)) F) F)) (MetaClose.k3 carry pullF pullB meet nest F F
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F B B (tri B (tri B B (tri (tri B B F) T F)) F) F)) (Base6.trans meet nest pullF (carry _ _ F F
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.n23
  carry pullF pullB meet nest B B B (tri (tri B B F) T F) F) (MetaClose.k3 carry pullF pullB meet nest B B
  (Base6.trans meet nest pullF (carry _ _ B F (Base6.glue_of carry pullF pullB meet nest B B F T F)) (Base6.n23 carry
  pullF pullB meet nest B B B (tri F T F) F))))) (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT
  eBFT eTFB eBTF eFTB meet nest (tri B (tri F T F) F))))) (Base6.symm meet nest pullF (nest F F F (tri F F (tri F F
  (tri B (tri F T F) F))) F)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri F F F) F F (tri F
  F (tri B (tri F T F) F)) F)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri (tri F F F) F
  F) F F (tri B (tri F T F) F) F) (MetaClose.k3 carry pullF pullB meet nest (tri (tri F F F) F F) F (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F B (tri F T F) F F) (MetaClose.k3
  carry pullF pullB meet nest F B (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB F)
  (nest F F F F B)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  F B F (tri F F F) B)) (carry _ _ F B (Base6.exch_of carry pullF pullB meet nest eBFT F))))))))))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri (tri F F F) F F) F (tri F
  (tri F F (tri F T F)) B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest (tri F F (tri (tri F F F) F F)) F F (tri F F (tri F T F)) B)) (Base6.symm meet nest pullF (nest (tri (tri
  F F (tri (tri F F F) F F)) F F) F F (tri F T F) B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest (tri F T F) B (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB
  meet nest F F (MetaClose.k1 carry pullF pullB meet nest F F (Base6.symm meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest F F (tri F F F) F F)))) (Base6.trans meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest
  (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest T) (tri F F (tri F F F))) (MetaClose.k1 carry
  pullF pullB meet nest B B (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans
  meet nest pullF (nest F F (tri F F F) B B) (Base6.trans meet nest pullF (carry _ _ F B (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest F F F F B)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet
  nest eTFB F)))) (Base6.symm meet nest pullF (nest F (tri F T F) F F B))))) (Spine.Six.flip4FB carry pullF pullB meet
  nest eFBT (tri F (tri F T F) F))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri (tri (tri
  (tri F (tri F T F) F) B B) B T) B B) F T F B)) (MetaClose.k1 carry pullF pullB meet nest F B (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (nest (tri (tri (tri F (tri F T F) F) B B) B T) B B F T) (Base6.trans meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri F (tri F T F) F) B B) B T (tri B B F) T) (MetaClose.k3
  carry pullF pullB meet nest (tri (tri F (tri F T F) F) B B) B (Base6.symm meet nest pullF h)))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri F (tri F T F) F) B B) B
  F (tri B B F) F)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri B B F) F (Base6.symm
  meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF (tri F (tri F T F) F)))) (Base6.symm meet nest
  pullF (nest (tri (tri (tri F (tri F T F) F) T B) B B) B B F F)))))))) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB (tri (tri (tri (tri F (tri F T F) F) T B) B B) B B)))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T F (nest (tri (tri F (tri F
  T F) F) T B) B B B B)) (Base6.trans meet nest pullF (nest (tri (tri F (tri F T F) F) T B) (tri B B B) B T F) (carry
  _ _ (tri (tri F (tri F T F) F) T B) F (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest
  eFBT B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri (tri F
  (tri F T F) F) T B) (tri B F B) B B F)) (MetaClose.k1 carry pullF pullB meet nest B F (Base6.symm meet nest pullF
  (nest (tri (tri F (tri F T F) F) T B) B F B B)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eTBF (tri (tri (tri F (tri F T F) F) T B) B F))) (MetaClose.k1 carry
  pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB
  meet nest T B (Base6.glue_of carry pullF pullB meet nest (tri F (tri F T F) F) T B B F)) (nest (tri F (tri F T F) F)
  T (tri B B F) T B)) (Base6.trans meet nest pullF (carry _ _ (tri F (tri F T F) F) B (Base6.symm meet nest pullF h))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri F (tri F T F) F) F (tri B B F) F B))
  (MetaClose.k1 carry pullF pullB meet nest F B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F (tri
  F T F) F F (tri B B F)) (Base6.trans meet nest pullF (carry _ _ F (tri B B F) (Spine.Six.flip4FB carry pullF pullB
  meet nest eTFB F)) (Base6.n23 carry pullF pullB meet nest F (tri F F F) F B (tri B B F)))) (Base6.trans meet nest
  pullF (MetaClose.k3 carry pullF pullB meet nest F (tri F F F) (Base6.exch_of carry pullF pullB meet nest eFBT F))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri F F F) B B
  (tri B T F))) (carry _ _ F (tri B T F) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F
  B B) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB B))))))))))))))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest
  eFBT (tri F (tri T F (tri F F B)) (tri B T F))) (MetaClose.k1 carry pullF pullB meet nest B T (Base6.trans meet nest
  pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest F (tri T F (tri F F B)) B T F))) (nest (tri F (tri T F (tri F F B)) B) T F B B)))) (Base6.trans meet nest
  pullF (nest (tri F (tri T F (tri F F B)) B) (tri T F B) B B T) (carry _ _ (tri F (tri T F (tri F F B)) B) T
  (Spine.Six.flip4FB carry pullF pullB meet nest eFBT T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest (tri F (tri T F (tri F F B)) B) (tri T B B) B T T)) (MetaClose.k1 carry pullF
  pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri
  F (tri T F (tri F F B)) B) T B B B)) (Spine.Six.flip4FB carry pullF pullB meet nest eTBF (tri F (tri T F (tri F F
  B)) B))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B F (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest B B (Base6.symm meet nest pullF (nest F T F (tri F F B) B))) (Base6.trans
  meet nest pullF (nest (tri F T F) (tri F F B) B B B) (carry _ _ (tri F T F) B (Spine.Six.flip4FB carry pullF pullB
  meet nest eFBT F))))) (Base6.glue_of carry pullF pullB meet nest (tri F T F) (tri (tri F B B) B T) B B F)))))
  (Base6.trans meet nest pullF (nest (tri F T F) (tri (tri F B B) B T) (tri B B F) T T) (carry _ _ (tri F T F) T
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F B B) B T
  (tri B B F) T) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri F B B) B (Base6.symm meet
  nest pullF h)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F B B) B F (tri B B F)
  F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri B B
  F) F (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF F))) (Base6.n23 carry pullF
  pullB meet nest (tri (tri F T B) B B) B B F F)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet
  nest (tri F T B) B B B (tri B F F)) (MetaClose.k3 carry pullF pullB meet nest (tri F T B) B (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF F)) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T B B B F)) (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eTBF T)))))))))))))) (nest (tri F T F) (tri (tri F T B) B (tri (tri T
  T B) B B)) T F F)))))) (nest (tri F T F) (tri (tri (tri F T B) B (tri (tri T T B) B B)) T F) F F B))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (carry _ _ (tri F T F) B (Base6.trans meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eTFB (tri (tri F T B) B (tri (tri T T B) B B))) (MetaClose.k1 carry
  pullF pullB meet nest F B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri F T B) B (tri (tri T
  T B) B B) F F) (carry _ _ (tri F T B) F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ B F
  (nest T T B B B)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B T (tri T B B) B F)
  (MetaClose.k3 carry pullF pullB meet nest B T (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eTBF T)) (nest T T B B B))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T T (tri T B B) B)) (Base6.trans meet nest
  pullF (carry _ _ B B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB B))) (Base6.symm
  meet nest pullF (nest B F T (tri T T B) B))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest
  (tri F T B) (tri B F T) (tri T T B) B F) (Base6.trans meet nest pullF (nest F T B (tri B F T) (tri (tri T T B) B F))
  (carry _ _ F (tri (tri T T B) B F) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest T B B F T)) (Base6.symm meet nest pullF h))))))))) (Base6.symm meet nest pullF (nest (tri F T F)
  (tri F (tri F (tri B B F) F) (tri (tri T T B) B F)) F B B))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
  pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest F T F (tri F (tri F (tri B B F) F) (tri (tri T T B) B F)) F) (Base6.trans meet
  nest pullF (carry _ _ F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest T F (Base6.n23 carry pullF pullB meet nest F F (tri B B F) F (tri (tri T T
  B) B F))) (Base6.exch_of carry pullF pullB meet nest eTFB (tri (tri B B F) F (tri (tri T T B) B F)))) (Base6.trans
  meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (MetaClose.k3 carry pullF pullB meet nest F B (nest B B F F (tri (tri T T B) B F))) (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest F B B (tri B F F) (tri (tri T T B) B F)))) (Base6.trans meet nest pullF
  (carry _ _ F (tri (tri T T B) B F) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF F)))
  (Base6.n23 carry pullF pullB meet nest F T B (tri B B F) (tri (tri T T B) B F))))) (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eBFT (tri B (tri B B F) (tri (tri T T B) B F)))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B F (MetaClose.k3 carry pullF pullB
  meet nest F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B F (tri (tri T T B) B F))
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF (tri (tri T T B) B F)))))) (Base6.symm
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest B F F F (tri T B (tri B B (tri (tri T T B) B F))))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B F F) F T
  B (tri B B (tri (tri T T B) B F)))) (MetaClose.k1 carry pullF pullB meet nest B (tri B B (tri (tri T T B) B F))
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B))))))) (Base6.n23 carry pullF
  pullB meet nest F (tri (tri B B F) F F) B (tri B B (tri (tri T T B) B F)) F))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest F (tri B B F) F F (tri B (tri B B (tri (tri T T B) B F)) F))) (Base6.trans meet
  nest pullF (MetaClose.k1 carry pullF pullB meet nest F (tri B (tri B B (tri (tri T T B) B F)) F) h) (MetaClose.k3
  carry pullF pullB meet nest (tri T (tri B B F) T) F (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B B (tri (tri T T B) B F) F) (Base6.trans meet nest pullF (MetaClose.k3
  carry pullF pullB meet nest B B (Base6.trans meet nest pullF (carry _ _ B F (Base6.glue_of carry pullF pullB meet
  nest T T B B F)) (Base6.n23 carry pullF pullB meet nest B T T (tri B B F) F))) (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eFBT (tri T (tri B B F) F))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F B B B (tri T (tri B B F)
  F))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F B B) B T (tri B B F) F)))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri B B F) F (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eFBT F))) (nest (tri F F B) B B (tri B B F) F)))))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest
  (tri T (tri B B F) T) F (tri F F B) (tri B B (tri B B F)) F)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
  pullB meet nest (tri B B (tri B B F)) F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T
  (tri B B F) T F (tri F F B)) (MetaClose.k3 carry pullF pullB meet nest T (tri B B F) (Base6.exch_of carry pullF
  pullB meet nest eTFB B)))) (Base6.symm meet nest pullF (nest (tri T (tri B B F) (tri F F (tri F B B))) B B (tri B B
  F) F)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri (tri T (tri B B F) (tri F F (tri F B
  B))) B B) B B F F)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet
  nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri B B F) F F (tri F B
  B))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri T (tri B B F) F) F F B B)))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF
  carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest T) (tri (tri T (tri B B F) F) F F))) (nest (tri (tri (tri
  T (tri B B F) F) F F) F F) F F F F)))) (nest (tri (tri (tri T (tri B B F) F) F F) F F) (tri F F F) F F F)))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri (tri T (tri B B F)
  F) F F) F F (tri (tri F F F) F F) F) (Base6.trans meet nest pullF (nest (tri T (tri B B F) F) F F (tri F F (tri (tri
  F F F) F F)) F) (MetaClose.k1 carry pullF pullB meet nest (tri F F (tri F F (tri (tri F F F) F F))) F (Base6.symm
  meet nest pullF (nest T B B F F))))) (Base6.trans meet nest pullF (nest (tri T B B) F F (tri F F (tri F F (tri (tri
  F F F) F F))) F) (Base6.trans meet nest pullF (carry _ _ (tri T B B) F (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT
  eTFB eBTF eFTB meet nest (tri (tri F F F) F F))) (Base6.symm meet nest pullF (nest (tri T B B) B B (tri B B (tri B B
  (tri (tri F F F) F F))) F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ (tri (tri T B B)
  B B) F (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B B B (tri (tri F F F) F F))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri (tri T B B) B B) (tri B B B) B (tri (tri F F F)
  F F) F)) (Base6.symm meet nest pullF (nest (tri (tri (tri T B B) B B) (tri B B B) B) (tri F F F) F F F))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.symm
  meet nest pullF (nest (tri (tri (tri T B B) B B) (tri B B B) B) F F F F))) (Spine.Six.flip6FB carry pullF pullB meet
  nest (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest T) (tri (tri (tri T B B) B B) (tri B B B)
  B))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (nest
  (tri (tri (tri T B B) B B) (tri B B B) B) B B B B) (MetaClose.k1 carry pullF pullB meet nest (tri B B B) B
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri B B B) B (Base6.glue_of carry pullF
  pullB meet nest T B B B B)) (nest T B (tri B B B) (tri B B B) B))))) (Base6.glue_of carry pullF pullB meet nest (tri
  T (tri B (tri B B B) (tri B B B)) B) (tri B B B) B B B))))))) (Base6.trans meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest (tri T (tri B (tri B B B) (tri B B B)) B) (tri B B B) (tri B B B) B B) (Base6.glue_of carry
  pullF pullB meet nest T (tri B (tri B B B) (tri B B B)) B (tri B B B) (tri (tri B B B) B B))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `T` on the two sides of `BBB` -/
theorem p13_FT_BBB (h : K (tri F (tri B B B) F) (tri T (tri B B B) T)) :
    K F T :=
  pullB (tri (tri T T T) T T) (tri (tri T T T) T T) _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri (tri T T T) T T) (tri T T T) T T)) (carry
  _ _ F T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (nest (tri (tri T T T) T T) T T T T)) (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF
  pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest T) (tri T T T))) (Base6.trans meet nest pullF (MetaClose.k1 carry
  pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest F F (nest T T T F F)) (nest T (tri T T F) F F F)) (Base6.trans meet nest
  pullF (carry _ _ T F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB
  meet nest eTFB T) (Base6.glue_of carry pullF pullB meet nest T F F F B)) (Base6.trans meet nest pullF (Base6.exch_of
  carry pullF pullB meet nest eTFB B) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F B
  B))))) (Base6.symm meet nest pullF (nest T F (tri F F B) B F)))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (MetaClose.k1 carry pullF pullB meet nest B F (Base6.exch_of carry pullF pullB meet nest eTFB B))
  (Base6.glue_of carry pullF pullB meet nest F F (tri F B B) B F)) (Base6.trans meet nest pullF (MetaClose.k3 carry
  pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F B B B F) h) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (nest T B B B T)) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT T)) (nest T F B B B))))) (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest F F T (tri F B B) B)))))) (nest (tri F F T) (tri F B B) B F F)))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ (tri F F T) F (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest F B B B F) h) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T B
  B B T)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT
  T)) (Base6.glue_of carry pullF pullB meet nest T F B B B))))) (Base6.n23 carry pullF pullB meet nest (tri F F T) T F
  (tri B B B) F)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri F F T) T h) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F F T) T T (tri B B B)
  T)) (MetaClose.k1 carry pullF pullB meet nest (tri B B B) T (Base6.trans meet nest pullF (Spine.Six.flip4FB carry
  pullF pullB meet nest eFTB F) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F T T T B)
  (Base6.exch_of carry pullF pullB meet nest eFTB B)))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest F (tri T T (tri T B B)) (tri B B B) T T)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
  nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ F (tri B
  B B) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T B B))) (Base6.symm meet nest pullF
  (nest F T (tri T T B) B (tri B B B)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B (tri
  B B B) (Base6.exch_of carry pullF pullB meet nest eFTB B)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest (tri T T (tri T B B)) B B B B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest B B (MetaClose.k1 carry pullF pullB meet nest B B (Base6.symm meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest T T T B B)))) (Spine.Six.flip6FB carry pullF pullB meet nest
  (ThmEN.lapF carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest T) (tri T T T))) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest
  T T (nest T T T T T)) (nest T (tri T T T) T T T))) (Base6.glue_of carry pullF pullB meet nest T (tri (tri T T T) T
  T) T T T))))) (Base6.glue_of carry pullF pullB meet nest T (tri (tri T T T) T T) (tri T T T) T T))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `FFB` in the three places -/
theorem p123_FFF_FFB (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri F F B) (tri F F B) (tri F F B))) :
    K (tri F F F) (tri F F B) :=
  pullB (tri B (tri B B B) (tri B B B)) (tri B (tri B B B) (tri (tri B B B) B B)) _ _ (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest (tri F F F) (tri B (tri B B B) (tri B B B)) B (tri B B B) (tri (tri B B B) B B))) (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest (tri F F F) (tri (tri B (tri B B B) (tri B B B)) B (tri B B B)) (tri B
  B B) B B))) (Base6.trans meet nest pullF (carry _ _ (tri F F F) B (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri (tri B (tri B B B) (tri B B B)) B
  (tri B B B)) B B B B)) (MetaClose.k1 carry pullF pullB meet nest B B (MetaClose.k1 carry pullF pullB meet nest B B
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B (tri B B B) (tri B B B)) B B B B)))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF
  carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest T) (tri (tri B (tri B B B) (tri B B B)) B B)))
  (MetaClose.k1 carry pullF pullB meet nest F F (nest (tri (tri B (tri B B B) (tri B B B)) B B) F F F F))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri (tri B (tri B B B) (tri B B B)) B B) (tri F F
  F) F F F) (nest (tri B (tri B B B) (tri B B B)) B B (tri (tri F F F) F F) F)) (Base6.trans meet nest pullF (nest B
  (tri B B B) (tri B B B) (tri B B (tri (tri F F F) F F)) F) (carry _ _ B F (Base6.trans meet nest pullF (Base6.n23
  carry pullF pullB meet nest (tri B B B) B B B (tri B B (tri (tri F F F) F F))) (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest B B B B (tri B B (tri B B (tri (tri F F F) F F)))) (MetaClose.k3 carry
  pullF pullB meet nest B B (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB
  meet nest (tri (tri F F F) F F))))))))))) (nest F F F (tri B (tri B B (tri F F (tri F F (tri F F (tri (tri F F F) F
  F))))) F) B))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ F B (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F F B (tri B B (tri F F (tri F F (tri F F (tri (tri F F F) F F))))) F)) (carry _ _ F F (Base6.trans meet
  nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT (tri F F (tri F F (tri F F (tri (tri F F F) F F)))))
  (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest B T F F (tri F F (tri F F (tri (tri F F F) F F))))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B T F) F F F (tri F F (tri
  (tri F F F) F F)))) (MetaClose.k1 carry pullF pullB meet nest F (tri F F (tri (tri F F F) F F)) (Spine.Six.flip4FB
  carry pullF pullB meet nest eTFB B)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F B B (tri
  (tri (tri B F F) F B) F (tri F F (tri (tri F F F) F F))) F)) (Base6.n23 carry pullF pullB meet nest (tri F B B) (tri
  (tri B F F) F B) F (tri F F (tri (tri F F F) F F)) F))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest (tri F B B) (tri (tri B F F) F B) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (nest F F F (tri (tri F F F) F F) F)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
  nest (tri F F F) (tri F F F) F F F) h))) (carry _ _ (tri F B B) (tri (tri F F B) (tri F F B) (tri F F B))
  (Base6.glue_of carry pullF pullB meet nest B F F F B))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB
  meet nest (tri F B B) B F (tri F F B) (tri (tri F F B) (tri F F B) (tri F F B))) (MetaClose.k3 carry pullF pullB
  meet nest (tri F B B) B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri F F B) (tri F F B) (tri F F B) (tri F F
  B))) (carry _ _ F (tri F F B) (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F (tri F F F) (tri F F F) (tri F F F) (tri F F B)) (Base6.trans meet nest pullF (Base6.n23 carry
  pullF pullB meet nest F F F F (tri (tri F F F) (tri F F F) (tri F F B))) (MetaClose.k3 carry pullF pullB meet nest F
  F (MetaClose.k3 carry pullF pullB meet nest F F (Base6.glue_of carry pullF pullB meet nest F F F (tri F F F) (tri F
  F B))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT
  eTFB eBTF eFTB meet nest (tri F (tri F F F) (tri F F B))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest B B (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B B B (tri F (tri F F
  F) (tri F F B))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B (tri B B B) B (tri F (tri
  F F F) (tri F F B)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest B (tri B (tri B B B) B) F (tri F F F) (tri F F B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B (tri (tri B (tri B B B) B) F (tri F F F)) F F B)) (carry _ _ B B
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri B (tri B B B) B) F F F F))) (Base6.trans meet nest pullF
  (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest
  T) (tri B (tri B B B) B)) (MetaClose.k1 carry pullF pullB meet nest B B (nest (tri B (tri B B B) B) B B B
  B)))))))))))))) (Base6.n23 carry pullF pullB meet nest F (tri F B B) B (tri B (tri (tri (tri B (tri B B B) B) (tri B
  B B) B) B B) B) B)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F B B (tri B (tri B (tri (tri
  (tri B (tri B B B) B) (tri B B B) B) B B) B) B))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet
  nest (tri F F B) B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ B B (carry _ _ B B
  (Base6.glue_of carry pullF pullB meet nest (tri B (tri B B B) B) (tri B B B) B B B))) (Base6.n23 carry pullF pullB
  meet nest B B (tri (tri B (tri B B B) B) (tri B B B) (tri B B B)) B B)) (Base6.trans meet nest pullF (MetaClose.k3
  carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B (tri
  B B B) B) (tri B B B) (tri B B B) B B) (Base6.glue_of carry pullF pullB meet nest B (tri B B B) B (tri B B B) (tri
  (tri B B B) B B)))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B B (tri B B B) (tri B
  (tri B B B) (tri (tri B B B) B B))))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F F
  B) B (tri B B B) (tri B B B) (tri B (tri B B B) (tri (tri B B B) B B))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `FBF` in the three places -/
theorem p123_FFF_FBF (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri F B F) (tri F B F) (tri F B F))) :
    K (tri F F F) (tri F B F) :=
  pullF (tri B (tri B B B) (tri B B B)) (tri B (tri B B B) (tri (tri B B B) B B)) _ _ (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest (tri B (tri B B B) (tri B B B)) B (tri B B B) (tri (tri B B B) B B) (tri F F F)))
  (Base6.symm meet nest pullF (nest (tri (tri B (tri B B B) (tri B B B)) B (tri B B B)) (tri B B B) B B (tri F F F))))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B (tri F F F) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri (tri B (tri B B B) (tri B B B)) B (tri B B B)) B
  B B B)) (MetaClose.k1 carry pullF pullB meet nest B B (MetaClose.k1 carry pullF pullB meet nest B B (Base6.symm meet
  nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B (tri B B B) (tri B B B)) B B B B))))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB
  eTBF eFBT eBFT eTFB eBTF eFTB meet nest T) (tri (tri B (tri B B B) (tri B B B)) B B))) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B (tri B B B) (tri B B B)) B B F
  F) (MetaClose.k1 carry pullF pullB meet nest B (tri B F F) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest B (tri B B B) B B B)))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B (tri
  (tri B B B) B B) B B (tri B F F)) (MetaClose.k3 carry pullF pullB meet nest B (tri (tri B B B) B B) (Base6.symm meet
  nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF F)))))) (Base6.glue_of carry pullF pullB meet nest B (tri
  (tri B B B) B B) (tri T B (tri B B F)) F F)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B
  (tri B B B) B B (tri (tri T B (tri B B F)) F F)) (Base6.n23 carry pullF pullB meet nest B B B B (tri B B (tri (tri T
  B (tri B B F)) F F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (ThmEN.lapF carry pullF pullB eFTB
  eBTF eTBF eFBT eTFB eBFT meet nest (tri (tri T B (tri B B F)) F F)) (MetaClose.k3 carry pullF pullB meet nest T T
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest T T (nest T B (tri B B F) F F)) (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest T T T (tri B (tri B B F) F) F)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest T T T (tri T T (tri B (tri B B F) F)) F))))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest T T T (tri T T (tri T T (tri B (tri B B F) F))) F)) (carry _ _ T F
  (Base6.trans meet nest pullF (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri B (tri B B
  F) F)) (MetaClose.k3 carry pullF pullB meet nest F F (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri B B F) F)) (carry _ _ F F
  (Base6.exch_of carry pullF pullB meet nest eFBT F)))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T F F (tri F F (tri F (tri B B (tri B T F)) F))
  F)) (Base6.symm meet nest pullF (nest (tri T F F) F F (tri F (tri B B (tri B T F)) F) F))) (Base6.trans meet nest
  pullF (carry _ _ (tri (tri T F F) F F) F (Base6.symm meet nest pullF (nest F B B (tri B T F) F))) (Base6.n23 carry
  pullF pullB meet nest (tri (tri T F F) F F) (tri F B B) (tri B T F) F F))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri (tri T F F) F F) (tri F B B) (Spine.Six.flip4FB carry
  pullF pullB meet nest eTFB B)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri (tri T F F) F
  F) (tri F B B) (tri B F F) F B))) (Base6.trans meet nest pullF (carry _ _ (tri (tri T F F) F F) B (Base6.trans meet
  nest pullF (nest F B B (tri B F F) F) (carry _ _ F F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
  meet nest eTBF F))))) (Base6.trans meet nest pullF (nest (tri T F F) F F (tri F (tri T B (tri B B F)) F) B) (carry _
  _ (tri T F F) B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3
  carry pullF pullB meet nest F F (Base6.n23 carry pullF pullB meet nest F T B (tri B B F) F)) (Base6.symm meet nest
  pullF (Base6.exch_of carry pullF pullB meet nest eBFT (tri B (tri B B F) F)))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B F F F (tri B (tri B B F) F))) (Base6.symm
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B F F) F B (tri B B F) F)))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri B B F) F (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB B)) (nest B T F F F)))
  (Base6.symm meet nest pullF (nest (tri B (tri T F F) F) B B F F))) (Base6.trans meet nest pullF (MetaClose.k1 carry
  pullF pullB meet nest F F (Base6.trans meet nest pullF (nest B (tri T F F) F B B) (Base6.trans meet nest pullF
  (carry _ _ B B (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB T))) (Base6.symm meet
  nest pullF (nest B (tri T T F) F F B))))) (nest (tri B (tri T T F) F) F B F F))))))))))) (nest (tri T F F) (tri (tri
  B (tri T T F) F) (tri F B F) F) B F F))))) (Base6.trans meet nest pullF (nest (tri T F F) (tri (tri (tri B (tri T T
  F) F) (tri F B F) F) B F) F B (tri F F F)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T
  F F) (tri (tri (tri (tri B (tri T T F) F) (tri F B F) F) B F) F B) F F F))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ (tri T F F) F (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri (tri (tri B (tri T T F) F) (tri F B F) F) B F)
  F B F F) (MetaClose.k1 carry pullF pullB meet nest (tri F B F) F (Base6.glue_of carry pullF pullB meet nest (tri B
  (tri T T F) F) (tri F B F) F B F))) (Base6.trans meet nest pullF (nest (tri B (tri T T F) F) (tri F B F) (tri F B F)
  (tri F B F) F) (carry _ _ (tri B (tri T T F) F) F (Base6.symm meet nest pullF h)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri B (tri T T F) F) (tri F F F) (tri F F F) (tri F
  F F) F)) (Base6.symm meet nest pullF (nest (tri (tri B (tri T T F) F) (tri F F F) (tri F F F)) F F F F)))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (MetaClose.k1 carry pullF pullB meet nest
  F F (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B (tri T T F) F) (tri F F F) F F
  F)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest
  (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest T) (tri (tri B (tri T T F) F) (tri F F F) F)))
  (MetaClose.k1 carry pullF pullB meet nest T T (nest (tri (tri B (tri T T F) F) (tri F F F) F) T T T T))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri (tri B (tri T T F)
  F) (tri F F F) F) (tri T T T) T T T) (MetaClose.k1 carry pullF pullB meet nest (tri (tri T T T) T T) T (MetaClose.k1
  carry pullF pullB meet nest (tri F F F) F (Base6.symm meet nest pullF (nest B T T F F))))) (Base6.trans meet nest
  pullF (nest (tri (tri B T T) F F) (tri F F F) F (tri (tri T T T) T T) T) (Base6.trans meet nest pullF (nest (tri B T
  T) F F (tri (tri F F F) F (tri (tri T T T) T T)) T) (carry _ _ (tri B T T) T (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest F F (Base6.glue_of carry pullF pullB meet nest F F F F (tri (tri T T T) T
  T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT
  eTBF meet nest (tri (tri T T T) T T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T T
  (tri T T (tri (tri T T T) T T)))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest (tri B T T) T (tri T T T) (tri T T (tri (tri T T T) T T)) T)) (Base6.symm meet nest pullF (nest
  (tri (tri B T T) T (tri T T T)) T T (tri (tri T T T) T T) T))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (nest (tri (tri (tri B T T) T (tri T T T)) T T) (tri T T T) T T T)) (Base6.trans meet nest pullF (MetaClose.k1
  carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest (tri (tri (tri B T T) T (tri T T T)) T T) T T T T)) (Spine.Six.flip6FB carry
  pullF pullB meet nest (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest T) (tri (tri B T T) T
  (tri T T T)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.glue_of carry pullF
  pullB meet nest (tri (tri B T T) T (tri T T T)) F F F F)) (Base6.trans meet nest pullF (nest (tri (tri B T T) T (tri
  T T T)) F (tri F F F) F F) (nest (tri B T T) T (tri T T T) (tri F (tri F F F) F) F)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest B T T (tri T (tri T T T) (tri F (tri F F F) F)) F) (carry _ _ B F (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.n23 carry pullF
  pullB meet nest T T T T (tri F (tri F F F) F))) (Base6.trans meet nest pullF (ThmEN.lapF carry pullF pullB eBFT eTFB
  eFTB eBTF eFBT eTBF meet nest (tri F (tri F F F) F)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest F F F F (tri F F (tri F (tri F F F) F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest F (tri F F F) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest F F F (tri F F F) F))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri F F F)
  (tri F F F) (tri F F F) F))) (Base6.trans meet nest pullF (carry _ _ F F h) (Base6.symm meet nest pullF (nest F (tri
  F B F) (tri F B F) (tri F B F) F))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri F
  (tri F B F) (tri F B F)) (tri F B F) F F) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B
  (tri F (tri F B F) (tri F B F)) (Spine.Six.flip4FB carry pullF pullB meet nest eBFT F)) (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest B (tri F (tri F B F) (tri F B F)) (tri F F F) F T)))))))
  (Spine.Six.flip4FB carry pullF pullB meet nest eFTB (tri B (tri F (tri F B F) (tri F B F)) (tri F F F)))))))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri T F F) (tri (tri B (tri F (tri F B F) (tri F B
  F)) (tri F F F)) T T) T B F)) (MetaClose.k1 carry pullF pullB meet nest B F (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri T F F) (tri B (tri
  F (tri F B F) (tri F B F)) (tri F F F)) T T T)) (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest T F F (tri B (tri F (tri F B F) (tri F B F))
  (tri F F F)) T) (carry _ _ T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F F B (tri F (tri F B F) (tri F B F)) (tri F F F))) (carry _ _ F (tri F F F)
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F B F (tri F B
  F) (tri F B F))) (Base6.symm meet nest pullF h)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
  nest F (tri F F F) (tri F F F) (tri F F F) (tri F F F)) (MetaClose.k3 carry pullF pullB meet nest F (tri F F F)
  h))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T F (tri F F F) (tri (tri F B F) (tri F B F)
  (tri F B F)) T)) (MetaClose.k1 carry pullF pullB meet nest (tri (tri F B F) (tri F B F) (tri F B F)) T
  (Base6.exch_of carry pullF pullB meet nest eTFB F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (nest F F (tri F B F) (tri (tri F B F) (tri F B F) (tri F B F)) T) (carry _ _ F T (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F (tri F B F) (tri F B F) (tri F B F) (tri F B F))) (carry _ _ F (tri F B F) (Base6.symm meet nest pullF
  h))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F (tri F F F) (tri F F F) (tri F F F) (tri F B
  F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri F (tri F F F) (tri F F F)) F F F (tri F B
  F))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri F (tri F F F) (tri F F F)) F
  F) F F B F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest
  B F (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (MetaClose.k1 carry pullF pullB meet
  nest F F (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F (tri F F F) F F F)))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF
  pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest T) (tri F (tri F F F) F))) (nest (tri (tri F (tri F F F) F) T T) T T T
  T)))) (Base6.trans meet nest pullF (nest (tri (tri F (tri F F F) F) T T) (tri T T T) T B F) (carry _ _ (tri (tri F
  (tri F F F) F) T T) F (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFTB T)))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri (tri F (tri F F F) F) T T) (tri T F T) T T F))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T F (Base6.symm meet nest pullF (nest (tri
  (tri F (tri F F F) F) T T) T F T T))) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest
  eBTF (tri (tri (tri F (tri F F F) F) T T) T F))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest F (tri (tri (tri (tri F (tri F F F) F) T T) T F) B T) T T T)) (MetaClose.k1 carry pullF pullB meet nest T T
  (Base6.symm meet nest pullF (nest F (tri (tri (tri F (tri F F F) F) T T) T F) B T T)))))))) (Base6.trans meet nest
  pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest T) (tri F (tri (tri (tri F (tri F F F) F) T T) T F) B)) (Base6.trans meet nest pullF (MetaClose.k1 carry
  pullF pullB meet nest F F (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (MetaClose.k1
  carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ F B (nest (tri
  F (tri F F F) F) T T T F)) (Base6.n23 carry pullF pullB meet nest F (tri F (tri F F F) F) (tri T T T) F B))
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F (tri F F F) F (tri (tri T T T) F B))
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.glue_of carry pullF pullB meet
  nest F F F F (tri (tri T T T) F B))) (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF
  eFBT eTBF meet nest (tri (tri T T T) F B)))))))) (nest (tri T T (tri T T (tri T T (tri (tri T T T) F B)))) F F F
  F))) (nest (tri T T (tri T T (tri T T (tri (tri T T T) F B)))) (tri F F F) F F F)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T T (tri T T (tri (tri T T T) F
  B))) (tri (tri F F F) F F) F) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (nest T T (tri T T (tri (tri T T T) F B)) (tri (tri F F F) F F) F) (carry _ _ T F
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB
  meet nest T T T (tri (tri T T T) F B) (tri (tri F F F) F F)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest T T (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri T T T) F B (tri (tri
  F F F) F F)) (Base6.n23 carry pullF pullB meet nest T T T T (tri F B (tri (tri F F F) F F))))) (ThmEN.lapF carry
  pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri F B (tri (tri F F F) F F))))) (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest
  F F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB (tri (tri F F F) F F)))) (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T F (tri F F (tri (tri F F F) F F)))))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F T F) (tri F F (tri (tri F
  F F) F F)))) (carry _ _ F (tri F F (tri (tri F F F) F F)) (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest eBFT F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest F (tri B F (tri F F F)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F
  (nest F F F F F)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F (tri F F F) F))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F B F (tri F F F) (tri (tri F F F) (tri F F F) F)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F B F) (tri F F F) (tri F F F) (tri F F F)
  F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ (tri F B F) F h) (Base6.symm meet nest
  pullF (nest (tri F B F) (tri F B F) (tri F B F) (tri F B F) F))) (Base6.trans meet nest pullF (MetaClose.k1 carry
  pullF pullB meet nest (tri F B F) F (Base6.symm meet nest pullF h)) (nest (tri F F F) (tri F F F) (tri F F F) (tri F
  B F) F))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri F F F) (tri (tri F F F)
  (tri F F F) (tri F B F)) F F) (Base6.n23 carry pullF pullB meet nest T F F F (tri (tri (tri F F F) (tri F F F) (tri
  F B F)) F F)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest eBTF (tri F F (tri (tri (tri F F F) (tri F F F) (tri F B F)) F F)))) (Base6.trans meet nest pullF (MetaClose.k3
  carry pullF pullB meet nest B T (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest F F (Base6.n23 carry pullF pullB meet nest (tri F F F) F F F (tri F B F)))
  (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F F F) F (tri F F (tri F B F)) F F)
  (Base6.glue_of carry pullF pullB meet nest F F F F (tri (tri F F (tri F B F)) F F))))) (Base6.symm meet nest pullF
  (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri (tri F F (tri F B F)) F F))))
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest
  T T (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eTFB F))) (nest T F (tri F F F) F F))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T T (tri F (tri F F F) F) F)))) (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest T T T (tri T T (tri F (tri F F F) F)) F)))) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri T T (tri T T (tri F (tri F F F) F))) F)) (carry _
  _ T F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF
  eFBT eTBF meet nest (tri F (tri F F F) F)) (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F
  (tri F (tri F F F) F))) (MetaClose.k3 carry pullF pullB meet nest (tri F F F) F (Base6.n23 carry pullF pullB meet
  nest F F F F F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  (tri F F F) F F F (tri F F F))) h)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest F F (tri F B F) (tri F B F) (tri F B F))) (MetaClose.k1 carry pullF pullB meet nest (tri F B
  F) (tri F B F) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB F))))))))))) (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest B T T T (tri T (tri (tri T F (tri F F F)) (tri F B F) (tri F
  B F)) F)))))))))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B (tri T T T) (tri T (tri
  (tri T F (tri F F F)) (tri F B F) (tri F B F)) F) B F) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
  meet nest B (tri T T T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest T (tri (tri T F (tri F F F)) (tri F B F) (tri F B F)) F B F) (Base6.n23 carry pullF pullB meet nest T (tri
  T F (tri F F F)) (tri F B F) (tri F B F) (tri F B F))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
  meet nest T (tri T F (tri F F F)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF h) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F F F) (tri F F F) F F F))
  (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest
  (tri F F F) F F F F) (nest F F F F (tri F F F))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T (tri T F (tri F F F)) (tri F (tri F F F) (tri F F F)) F F)) (carry _ _ T F
  (Base6.trans meet nest pullF (nest T F (tri F F F) (tri F (tri F F F) (tri F F F)) F) (carry _ _ T F (Base6.trans
  meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F (tri F (tri F F F) (tri F F F))) (Base6.trans meet
  nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest F F F (tri F F F) (tri F F F))) (Base6.trans meet nest pullF h
  (Base6.glue_of carry pullF pullB meet nest F B F (tri F B F) (tri F B F))))) (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eTFB (tri F (tri F B F) (tri F B F))))))))))))) (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest B (tri T T T) T (tri T (tri T F (tri F F (tri F (tri F B F) (tri F B
  F)))) F) F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ B
  F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T T T (tri
  T (tri T F (tri F F (tri F (tri F B F) (tri F B F)))) F)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest T T (MetaClose.k3 carry pullF pullB meet nest T T (Base6.n23 carry pullF pullB meet nest T T F (tri
  F F (tri F (tri F B F) (tri F B F))) F))) (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri
  F (tri F F (tri F (tri F B F) (tri F B F))) F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F (tri F F (tri F (tri F F (tri F (tri F B
  F) (tri F B F))) F)))) (MetaClose.k3 carry pullF pullB meet nest F (tri F F F) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F (tri F F (tri F (tri F B F) (tri F B
  F))) F)) (carry _ _ (tri F F F) F (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F (tri
  F B F) (tri F B F))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest F (tri F F F) (tri F F F) (tri (tri F F F) (tri F B F) (tri F B F)) F)) (carry _ _ F F (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest (tri F F F) (tri F F F) (tri F F F) (tri F B F) (tri F B F))) (MetaClose.k1 carry pullF pullB
  meet nest (tri F B F) (tri F B F) h)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F
  B F) (tri F B F) (tri F B F) (tri F B F) (tri F B F)) (MetaClose.k3 carry pullF pullB meet nest (tri F B F) (tri F B
  F) (Base6.symm meet nest pullF h)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest (tri F B F) (tri F B F) (tri F F F) (tri F F F) (tri F F F))) (carry _
  _ (tri F B F) (tri F F F) (Base6.trans meet nest pullF (nest F B F (tri F F F) (tri F F F)) (carry _ _ F (tri F F F)
  (Base6.exch_of carry pullF pullB meet nest eBFT F))))) (Base6.trans meet nest pullF (nest F B F (tri F (tri F F (tri
  F T F)) (tri F F F)) (tri F F F)) (carry _ _ F (tri F F F) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest B F (Base6.n23 carry pullF pullB meet nest F F F (tri F T F) (tri F F F))) (Base6.exch_of carry
  pullF pullB meet nest eBFT (tri F (tri F T F) (tri F F F))))))))))))) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest B F (tri F (tri F F (tri F T (tri F (tri F T F) (tri F F F)))) (tri F F F)) F F)) (MetaClose.k1
  carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest B F (Base6.n23 carry pullF pullB meet nest F F F (tri F T (tri F (tri F T F) (tri F F F))) (tri F F
  F))) (Base6.exch_of carry pullF pullB meet nest eBFT (tri F (tri F T (tri F (tri F T F) (tri F F F))) (tri F F F))))
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F T (carry _ _ F (tri F F F) (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest F T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest F (tri F T F) F F F)) (Base6.trans meet nest pullF (carry _ _ F F (Spine.Six.flip4FB
  carry pullF pullB meet nest eTFB F)) (Base6.n23 carry pullF pullB meet nest F (tri F F F) F B F)))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T F (tri F F F) (tri F B F)))
  (carry _ _ F (tri F B F) (Base6.exch_of carry pullF pullB meet nest eTFB F)))))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F T F (tri F (tri F F (tri F B F)) (tri F B F)) (tri F F F)))) (Base6.trans
  meet nest pullF (carry _ _ F (tri F F F) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T F
  (Base6.n23 carry pullF pullB meet nest F F F (tri F B F) (tri F B F))) (Base6.trans meet nest pullF (Base6.exch_of
  carry pullF pullB meet nest eTFB (tri F (tri F B F) (tri F B F))) (MetaClose.k3 carry pullF pullB meet nest F F
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F B F (tri F B
  F) (tri F B F))) (Base6.symm meet nest pullF h)))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
  nest F F F (tri (tri F F F) (tri F F F) (tri F F F)) (tri F F F)) (MetaClose.k3 carry pullF pullB meet nest F F
  (Base6.trans meet nest pullF (carry _ _ F (tri F F F) (nest F F F (tri F F F) (tri F F F))) (Base6.n23 carry pullF
  pullB meet nest F F (tri F F (tri F F F)) (tri F F F) (tri F F F)))))))) (Base6.trans meet nest pullF (ThmEN.lapF
  carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri (tri F F (tri F F F)) (tri F F F) (tri F F F)))
  (MetaClose.k3 carry pullF pullB meet nest B B (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (MetaClose.k1 carry pullF pullB
  meet nest (tri F F F) (tri F F F) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri F (tri
  F F F) F) (tri F F F) (tri F F F))) (MetaClose.k1 carry pullF pullB meet nest (tri F F F) (tri F F F) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B F (tri F F F) F)) (carry _ _
  B F (Base6.exch_of carry pullF pullB meet nest eBFT F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest (tri B (tri F F (tri F T F)) F) F F F (tri F F F))) (MetaClose.k1 carry
  pullF pullB meet nest F (tri F F F) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F
  (Base6.symm meet nest pullF (nest B F F (tri F T F) F))) (Base6.trans meet nest pullF (nest (tri B F F) (tri F T F)
  F F F) (carry _ _ (tri B F F) F (Spine.Six.flip4FB carry pullF pullB meet nest eTFB F)))))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri B F F) (tri (tri F F F) F B)
  F) F F F F)) (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
  pullB meet nest F F (Base6.symm meet nest pullF (nest (tri B F F) (tri F F F) F B F))) (Spine.Six.flip4FB carry
  pullF pullB meet nest eBFT (tri (tri B F F) (tri F F F) F))))))))))))))) (Base6.trans meet nest pullF (nest B B (tri
  B B (tri (tri (tri (tri (tri B F F) (tri F F F) F) F F) F T) F F)) F F) (Base6.trans meet nest pullF (carry _ _ B F
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B B B (tri (tri (tri
  (tri (tri B F F) (tri F F F) F) F F) F T) F F) F)) (Base6.trans meet nest pullF (carry _ _ (tri B B B) F (nest (tri
  (tri (tri B F F) (tri F F F) F) F F) F T F F)) (Base6.n23 carry pullF pullB meet nest (tri B B B) (tri (tri (tri B F
  F) (tri F F F) F) F F) (tri F T F) F F))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3
  carry pullF pullB meet nest (tri B B B) (tri (tri (tri B F F) (tri F F F) F) F F) (Spine.Six.flip4FB carry pullF
  pullB meet nest eTFB F)) (carry _ _ (tri B B B) (tri (tri F F F) F B) (Base6.glue_of carry pullF pullB meet nest
  (tri B F F) (tri F F F) F F F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest (tri B B B) (tri (tri B F F) (tri F F F) (tri F F F)) (tri F F F) F B)) (carry _ _ (tri B B B) B
  (Base6.trans meet nest pullF (nest (tri B F F) (tri F F F) (tri F F F) (tri F F F) F) (carry _ _ (tri B F F) F
  h))))))) (Base6.n23 carry pullF pullB meet nest B (tri B B B) (tri (tri B F F) (tri (tri F B F) (tri F B F) (tri F B
  F)) F) B F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B
  (tri B B B) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest
  (tri B F F) (tri (tri F B F) (tri F B F) (tri F B F)) F B F) (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest (tri B F F) (tri F B F) (tri F B F) (tri F B F) (tri F B F)) (MetaClose.k3 carry pullF pullB meet
  nest (tri B F F) (tri F B F) (Base6.symm meet nest pullF h)))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B F F) (tri F B F) (tri F F F) (tri F
  F F) (tri F F F))) (carry _ _ (tri B F F) (tri F F F) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest
  (tri F B F) F F F (tri F F F))) (MetaClose.k1 carry pullF pullB meet nest F (tri F F F) (Spine.Six.flip4FB carry
  pullF pullB meet nest eBFT F))))) (Base6.trans meet nest pullF (nest B F F (tri (tri (tri F F F) F T) F (tri F F F))
  (tri F F F)) (carry _ _ B (tri F F F) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri (tri F F F) F
  T) F F F F)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F F F) F T (tri F F F) F)
  (Base6.glue_of carry pullF pullB meet nest F F F F (tri T (tri F F F) F))))) (ThmEN.lapF carry pullF pullB eTBF eFBT
  eBFT eTFB eBTF eFTB meet nest (tri T (tri F F F) F)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B (tri B B B) B (tri B B (tri B B (tri B B (tri T (tri F F F) F)))) (tri F F
  F))) (carry _ _ B (tri F F F) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B B B (tri B
  B (tri B B (tri B B (tri T (tri F F F) F))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (ThmEN.lapF
  carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri B B (tri B B (tri T (tri F F F) F))))) (MetaClose.k3
  carry pullF pullB meet nest F F (MetaClose.k3 carry pullF pullB meet nest F F (MetaClose.k3 carry pullF pullB meet
  nest F F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B B
  (tri T (tri F F F) F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest B (tri B B B) T (tri F F F) F)) (Base6.symm meet nest pullF (nest (tri B (tri B B B) T) F F F
  F)))))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B F F (tri F F (tri F F (tri (tri (tri
  B (tri B B B) T) F F) F F))) (tri F F F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri B F
  F) F F (tri F F (tri (tri (tri B (tri B B B) T) F F) F F)) (tri F F F))) (Base6.n23 carry pullF pullB meet nest (tri
  (tri B F F) F F) F F (tri (tri (tri B (tri B B B) T) F F) F F) (tri F F F))))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest (tri (tri B F F) F F) F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest F (tri (tri (tri B (tri B B B) T) F F) F F) F F F)) (carry _ _ F F (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF
  eFBT eBFT eTFB eBTF eFTB meet nest T) (tri B (tri B B B) T)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
  pullB meet nest B B (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B (tri B B B) T) B
  B B B) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B (tri B B B) T B (tri B B B))
  (MetaClose.k3 carry pullF pullB meet nest B (tri B B B) (Base6.exch_of carry pullF pullB meet nest eTBF B)))))
  (Base6.glue_of carry pullF pullB meet nest B (tri B B B) (tri B B (tri B F B)) B B))) (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B B B (tri (tri B B (tri B F B)) B B)) (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest B B (MetaClose.k3 carry pullF pullB meet nest B B (Base6.glue_of carry
  pullF pullB meet nest B B (tri B F B) B B))) (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT
  eBFT eTFB eBTF eFTB meet nest (tri (tri B F B) B B))))))))) (Base6.trans meet nest pullF (nest (tri B F F) F F F
  (tri F (tri F F (tri F F (tri F F (tri (tri B F B) B B)))) F)) (MetaClose.k3 carry pullF pullB meet nest (tri B F F)
  (tri F F F) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest F F F (tri F F (tri F F (tri (tri B F B)
  B B))) F)) (Base6.trans meet nest pullF (carry _ _ (tri F F F) F (Base6.symm meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest F F F F (tri (tri B F B) B B)))) (Base6.n23 carry pullF pullB meet nest (tri F F F) (tri F F
  F) F (tri (tri B F B) B B) F)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest (tri B F F) (tri F F F) (tri F F F) (tri F F F) (tri F (tri (tri B F B) B B) F))) (Base6.trans meet
  nest pullF (carry _ _ (tri B F F) (tri F (tri (tri B F B) B B) F) h) (Base6.n23 carry pullF pullB meet nest (tri B F
  F) (tri F B F) (tri F B F) (tri F B F) (tri F (tri (tri B F B) B B) F))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (nest B F F (tri F B F) (tri (tri F B F) (tri F B F) (tri F (tri (tri B F B) B B) F))) (Base6.trans
  meet nest pullF (carry _ _ B (tri (tri F B F) (tri F B F) (tri F (tri (tri B F B) B B) F)) (Base6.symm meet nest
  pullF (Base6.exch_of carry pullF pullB meet nest eTFB F))) (MetaClose.k3 carry pullF pullB meet nest B (tri T F (tri
  F F F)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri F B F) (tri F B F) (Base6.trans
  meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri B F B) B B F) (Base6.symm meet nest pullF (nest F B F
  B (tri B B F))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
  nest (tri F B F) (tri F B F) (tri F B F) B (tri B B F))) (MetaClose.k1 carry pullF pullB meet nest B (tri B B F)
  (Base6.symm meet nest pullF h))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest B (tri T F (tri F F F)) (tri (tri F F F) (tri F F F) (tri F F F)) B (tri B B F))) (Base6.trans meet
  nest pullF (carry _ _ B (tri B B F) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (nest T F (tri F F F) (tri (tri F F F) (tri F F F) (tri F F F)) B) (carry _ _ T B (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F F F F (tri (tri F F F) (tri F F F) (tri F F F))) (Base6.trans meet nest
  pullF (MetaClose.k3 carry pullF pullB meet nest F F (MetaClose.k3 carry pullF pullB meet nest F F (Base6.glue_of
  carry pullF pullB meet nest F F F (tri F F F) (tri F F F)))) (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF
  eFTB meet nest (tri F (tri F F F) (tri F F F))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
  nest T B B (tri B B (tri B B (tri F (tri F F F) (tri F F F)))) B) (MetaClose.k3 carry pullF pullB meet nest T B
  (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri F (tri F F F) (tri F F F))) B)))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF (tri B (tri B B (tri F (tri F F
  F) (tri F F F))) B)) (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (MetaClose.k3 carry pullF pullB meet nest B F (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B B (tri F (tri F F F) (tri F F F)) B) (MetaClose.k3 carry pullF pullB meet
  nest B B (Base6.n23 carry pullF pullB meet nest B F (tri F F F) (tri F F F) B))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF (tri (tri F F F) (tri F F F) B)))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B B B (tri (tri F F F) (tri F F F) B))))))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F T (tri B B B) (tri (tri F F F) (tri F F F)
  B)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri F T
  (tri B B B)) (tri F F F) (tri F F F) B)) (carry _ _ B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest (tri F T (tri B B B)) F F F (tri F F F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri (tri F T (tri B B B)) F F) F F F F)) (Spine.Six.flip6FB carry pullF
  pullB meet nest (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest T) (tri F T (tri B B
  B)))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B
  B (tri (tri (tri (tri F T (tri B B B)) B B) B B) B B) B)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest (tri B B B) (tri (tri (tri F T (tri B B B)) B B) B B) B B B)) (MetaClose.k1 carry pullF pullB meet nest B B
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri B B B) (tri (tri F T (tri B B B)) B B) B B B))
  (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (nest (tri B B B) (tri F T (tri B B B)) B B B)) (MetaClose.k1 carry pullF pullB meet nest B B
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri B B B) F T (tri B B B) B)) (Base6.trans meet
  nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri B B B) B (nest B B B F T)) (Base6.symm meet nest pullF
  (nest (tri B (tri B B F) T) B B B B)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest
  T) (tri B (tri B B F) T))) (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.glue_of
  carry pullF pullB meet nest (tri B (tri B B F) T) F F F F) (Base6.trans meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest B (tri B B F) T F (tri F F F)) (MetaClose.k3 carry pullF pullB meet nest B (tri B B F)
  (Base6.exch_of carry pullF pullB meet nest eTFB F))))))))))))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest B (tri (tri (tri (tri B (tri B B F) (tri F F (tri F B F))) F F) B B) B B) B B F)))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ B F (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF
  eFBT eBFT eTFB eBTF eFTB meet nest T) (tri (tri B (tri B B F) (tri F F (tri F B F))) F F))) (MetaClose.k1 carry
  pullF pullB meet nest F F (MetaClose.k1 carry pullF pullB meet nest F F (nest (tri B (tri B B F) (tri F F (tri F B
  F))) F F F F))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri (tri (tri B (tri B B F)
  (tri F F (tri F B F))) (tri F F F) F) F F) F F F) (carry _ _ B (tri F F F) (Base6.glue_of carry pullF pullB meet
  nest (tri B (tri B B F) (tri F F (tri F B F))) (tri F F F) F F F)))) (Base6.trans meet nest pullF (Base6.n23 carry
  pullF pullB meet nest B (tri B (tri B B F) (tri F F (tri F B F))) (tri F F F) (tri F F F) (tri F F F)) (Base6.trans
  meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B (tri B (tri B B F) (tri F F (tri F B F))) h) (Base6.symm
  meet nest pullF (nest B B (tri B B F) (tri F F (tri F B F)) (tri (tri F B F) (tri F B F) (tri F B F)))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B B (tri B B
  F)) F F (tri F B F) (tri (tri F B F) (tri F B F) (tri F B F))) (Base6.trans meet nest pullF (MetaClose.k3 carry
  pullF pullB meet nest (tri B B (tri B B F)) F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri F B F) (tri F B F) (tri F B F) (tri F B F))) (carry _
  _ F (tri F B F) (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest
  F (tri F F F) (tri F F F) (tri F F F) (tri F B F)) (Base6.n23 carry pullF pullB meet nest F F F F (tri (tri F F F)
  (tri F F F) (tri F B F)))))) (MetaClose.k1 carry pullF pullB meet nest F (tri F F (tri F F (tri (tri F F F) (tri F F
  F) (tri F B F)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B B F))))) (Base6.trans
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest B (tri B B B) F F (tri F F (tri F F (tri (tri F F F) (tri
  F F F) (tri F B F))))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B (tri B B B)
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF
  eFTB meet nest (tri (tri F F F) (tri F F F) (tri F B F))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest B B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B B (tri (tri F F F) (tri
  F F F) (tri F B F))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B B) (tri
  (tri F F F) (tri F F F) (tri F B F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest B (tri B B (tri B B B)) (tri F F F) (tri F F F) (tri F B F)))
  (carry _ _ B (tri F B F) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest
  (tri B B (tri B B B)) F F F (tri F F F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of
  carry pullF pullB meet nest (tri (tri B B (tri B B B)) F F) F F F F)) (Spine.Six.flip6FB carry pullF pullB meet nest
  (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest T) (tri B B (tri B B B))))) (Base6.trans meet
  nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.glue_of carry pullF pullB meet nest (tri B B (tri B
  B B)) B B B B)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B B (tri B B B)) B (tri
  B B B) B B) (Base6.glue_of carry pullF pullB meet nest B B (tri B B B) B (tri (tri B B B) B B))))))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (nest B B B (tri (tri B B B) B (tri (tri B B B) B B)) (tri F B F)))
  (carry _ _ (tri B B B) (tri F B F) (nest B B B B (tri (tri B B B) B B))))))) (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest B (tri B B B) (tri B B B) (tri B (tri B B B) (tri (tri B B B) B B)) (tri
  F B F)))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `FBB` in the three places -/
theorem p123_FFF_FBB (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri F B B) (tri F B B) (tri F B B))) :
    K (tri F F F) (tri F B B) :=
  pullB (tri B B B) (tri B (tri (tri B B B) B B) (tri (tri B B B) B B)) _ _ (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri F F F) (tri B B B)
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri B B B) B B (tri (tri B B B) B B))
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B B (tri B B (tri (tri B B B) B B)))
  (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri (tri B B B) B
  B)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri F F F) B B B (tri F F (tri F F (tri F F
  (tri (tri B B B) B B)))))) (MetaClose.k1 carry pullF pullB meet nest B (tri F F (tri F F (tri F F (tri (tri B B B) B
  B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F B
  B) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB B))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F F F B)) (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eTFB T))))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest (tri T T F) F F B (tri F F (tri F F (tri F F (tri (tri B B B) B
  B))))) (Base6.glue_of carry pullF pullB meet nest T T F F (tri F B (tri F F (tri F F (tri F F (tri (tri B B B) B
  B))))))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest eTFB (tri F F (tri F F (tri F F (tri (tri B B B) B B)))))) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F F (tri F F (tri F F (tri F F (tri (tri B B B) B B))))))
  (MetaClose.k3 carry pullF pullB meet nest T (tri F F F) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
  meet nest F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F (tri (tri B B B) B B))))
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F (tri F F F) (tri (tri B B B) B B)))))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri F F F) (tri F
  F F) (tri F F F) (tri (tri B B B) B B))) (Base6.trans meet nest pullF (carry _ _ T (tri (tri B B B) B B) h)
  (Base6.symm meet nest pullF (nest T (tri F B B) (tri F B B) (tri F B B) (tri (tri B B B) B B)))))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri T (tri F B B) (tri F B B)) F B B (tri
  (tri B B B) B B))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri (tri T (tri F B B)
  (tri F B B)) F B) B (nest B B B B B)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri
  (tri T (tri F B B) (tri F B B)) F B) B B (tri B B B) B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest (tri B B B) B (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF
  pullB meet nest eFBT (tri T (tri F B B) (tri F B B))) (MetaClose.k1 carry pullF pullB meet nest B T (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.symm meet nest
  pullF (nest T F B B (tri F B B)))) (Base6.trans meet nest pullF (nest (tri T F B) B (tri F B B) B B) (carry _ _ (tri
  T F B) B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B F B B B)) (Spine.Six.flip4FB carry pullF
  pullB meet nest eFBT B))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T F B) (tri B B
  B) B T B) (Base6.trans meet nest pullF (nest T F B (tri B B B) (tri B T B)) (carry _ _ T (tri B T B) (Base6.exch_of
  carry pullF pullB meet nest eFBT B)))))))) (nest (tri T (tri B B (tri B T B)) (tri B T B)) B T (tri B B B) B))
  (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri B B (tri B T B)) (tri B T B) (tri B T
  (tri B B B)) B) (Base6.n23 carry pullF pullB meet nest T B B (tri B T B) (tri (tri B T B) (tri B T (tri B B B))
  B))))))) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB (tri B (tri B T B) (tri (tri B
  T B) (tri B T (tri B B B)) B))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (MetaClose.k3 carry pullF pullB meet nest F T (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest B (tri B T B) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (carry _ _ (tri B T B) B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest B T B B B)) (Spine.Six.flip4FB carry pullF pullB meet nest eTBF B))) (Base6.n23 carry pullF pullB meet
  nest (tri B T B) (tri B B B) B F B)) (Base6.trans meet nest pullF (nest B T B (tri B B B) (tri B F B)) (carry _ _ B
  (tri B F B) (Base6.exch_of carry pullF pullB meet nest eTBF B))))) (Base6.n23 carry pullF pullB meet nest B B T B
  (tri B (tri B B (tri B F B)) (tri B F B)))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B
  B (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T B (Base6.n23 carry pullF pullB meet nest
  B B B (tri B F B) (tri B F B))) (Base6.exch_of carry pullF pullB meet nest eTBF (tri B (tri B F B) (tri B F B)))))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B B (tri B F (tri B (tri B F B) (tri B F
  B)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T B (tri
  B B B) (tri B F (tri B (tri B F B) (tri B F B))))) (carry _ _ T (tri B F (tri B (tri B F B) (tri B F B)))
  (Base6.exch_of carry pullF pullB meet nest eTBF B)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
  nest T B B (tri B F B) (tri B F (tri B (tri B F B) (tri B F B)))) (Base6.trans meet nest pullF (MetaClose.k3 carry
  pullF pullB meet nest T B (Base6.n23 carry pullF pullB meet nest B B F B (tri B F (tri B (tri B F B) (tri B F B)))))
  (Base6.exch_of carry pullF pullB meet nest eTBF (tri F B (tri B F (tri B (tri B F B) (tri B F B))))))))) (Base6.symm
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest F T B B (tri B F (tri F B (tri B F (tri B (tri B F B)
  (tri B F B)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
  nest (tri F T B) B B F (tri F B (tri B F (tri B (tri B F B) (tri B F B)))))) (MetaClose.k1 carry pullF pullB meet
  nest F (tri F B (tri B F (tri B (tri B F B) (tri B F B)))) (Spine.Six.flip4FB carry pullF pullB meet nest eTBF F))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri (tri F B B)
  B F) F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest F B B F (tri B (tri B F B) (tri B F B)))) (Base6.symm meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest (tri F B B) F B (tri B F B) (tri B F B)))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri F B B) F B) (tri B F B) B F B)) (MetaClose.k1 carry pullF
  pullB meet nest F B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri (tri F B B) F B) B F B
  B) (Base6.trans meet nest pullF (nest (tri F B B) F B B (tri F B B)) (Base6.symm meet nest pullF h)))))))
  (Base6.glue_of carry pullF pullB meet nest (tri F B B) B F F (tri (tri (tri F F F) (tri F F F) (tri F F F)) F B)))
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri F B B) B (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans
  meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F B (Base6.n23 carry pullF pullB meet nest (tri F F F) F F
  F (tri F F F))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F F F) F (tri F F (tri
  F F F)) F B) (Base6.glue_of carry pullF pullB meet nest F F F F (tri (tri F F (tri F F F)) F B))))) (ThmEN.lapF
  carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri (tri F F (tri F F F)) F B))) (Base6.trans meet nest
  pullF (MetaClose.k3 carry pullF pullB meet nest B B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
  nest B B B B (tri (tri F F (tri F F F)) F B)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B
  B B (tri B B B) (tri (tri F F (tri F F F)) F B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri B B (tri B B B)) (tri F F (tri F F F)) F
  B)) (carry _ _ B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri
  B B (tri B B B)) F F (tri F F F) F)) (Base6.symm meet nest pullF (nest (tri (tri B B (tri B B B)) F F) F F F F)))
  (Base6.trans meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF eFBT
  eBFT eTFB eBTF eFTB meet nest T) (tri B B (tri B B B))) (nest (tri (tri B B (tri B B B)) B B) B B B B)))))
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri (tri B B (tri B B B)) B B) (tri B B B) B
  B) (Base6.trans meet nest pullF (carry _ _ B (tri (tri B B B) B B) (Base6.glue_of carry pullF pullB meet nest B B
  (tri B B B) B B)) (Base6.n23 carry pullF pullB meet nest B B B (tri (tri B B B) B B) (tri (tri B B B) B B)))))))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F B B) B B B (tri B (tri (tri B B B) B B)
  (tri (tri B B B) B B))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `FBT` in the three places -/
theorem p123_FFF_FBT (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri F B T) (tri F B T) (tri F B T))) :
    K (tri F F F) (tri F B T) :=
  pullB (tri T (tri T T T) (tri T T T)) (tri T (tri T T T) (tri T T T)) _ _ (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest
  (tri F F F) T (tri T T T) (tri T T T) (tri T (tri T T T) (tri T T T))) (MetaClose.k3 carry pullF pullB meet nest
  (tri F F F) T (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T T T) T T T (tri T (tri T T
  T) (tri T T T))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T T T (tri T T (tri T
  (tri T T T) (tri T T T)))) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (MetaClose.k3
  carry pullF pullB meet nest T T (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri T T T) T T T)) (Base6.trans meet nest
  pullF (carry _ _ T T (nest T T T T T)) (Base6.n23 carry pullF pullB meet nest T T (tri T T T) T T))))) (ThmEN.lapF
  carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri (tri T T T) T T)))))))) (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest F F F T (tri T T (tri F F (tri F F (tri F F (tri (tri T T T) T T))))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT (tri T T
  (tri F F (tri F F (tri F F (tri (tri T T T) T T))))))) (MetaClose.k3 carry pullF pullB meet nest B F (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T T (tri F F (tri F F (tri F F (tri (tri T T T) T
  T)))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest B F F (tri F T T) (tri F F (tri F F (tri F F (tri (tri T T T) T T)))))) (Base6.trans meet nest
  pullF (carry _ _ B (tri F F (tri F F (tri F F (tri (tri T T T) T T)))) (Base6.symm meet nest pullF (Base6.exch_of
  carry pullF pullB meet nest eBFT T))) (Base6.n23 carry pullF pullB meet nest B B F (tri F F T) (tri F F (tri F F
  (tri F F (tri (tri T T T) T T))))))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F F F T (tri F F (tri F F (tri F F (tri (tri T T T) T T))))) (Base6.symm meet nest pullF (Base6.exch_of
  carry pullF pullB meet nest eBFT (tri F F (tri F F (tri F F (tri (tri T T T) T T))))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F F (tri F F (tri F F (tri F F (tri (tri T T
  T) T T)))))) (MetaClose.k3 carry pullF pullB meet nest B (tri F F F) (Base6.trans meet nest pullF (MetaClose.k3
  carry pullF pullB meet nest F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F (tri (tri
  T T T) T T)))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F (tri F F F) (tri (tri T
  T T) T T))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest B (tri F F F) (tri F F F) (tri F F F) (tri (tri T T T) T T))) (carry _ _ B (tri (tri T T
  T) T T) h)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri F B T) (tri F B T) (tri F B
  T) (tri (tri T T T) T T)) (Base6.n23 carry pullF pullB meet nest B F B T (tri (tri F B T) (tri F B T) (tri (tri T T
  T) T T))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  eTBF (tri B T (tri (tri F B T) (tri F B T) (tri (tri T T T) T T))))) (MetaClose.k3 carry pullF pullB meet nest T B
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest eFBT (tri (tri F B T) (tri F B T) (tri (tri T T T) T T)))) (MetaClose.k3 carry pullF pullB meet nest
  F B (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (nest F
  B T (tri F B T) (tri (tri T T T) T T)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri B T
  (tri F B T)) (tri T T T) T T)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B F (tri (tri
  B T (tri F B T)) (tri T T T) T) T))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest F B B (tri B F (tri (tri B T (tri F B T)) (tri T T T) T)) T)) (carry _ _ F T (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF
  (tri (tri B T (tri F B T)) (tri T T T) T))) (MetaClose.k3 carry pullF pullB meet nest T B (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B
  (Base6.glue_of carry pullF pullB meet nest B T (tri F B T) (tri T T T) T)) (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eFBT (tri (tri F B T) (tri T T T) T)))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F B B B (tri (tri F B T) (tri T T T) T)))
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri F B B) B (nest F B T (tri T T T) T))
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F B B) B F (tri B T (tri T T T)) T)))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri B T (tri T
  T T)) T (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF F))) (carry _ _ (tri (tri F
  T B) B B) T (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B T T T T)))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (nest (tri (tri F T B) B B) (tri B T T) T T T)) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (nest (tri F T B) B B (tri B T T) T) (carry _ _ (tri F T B) T (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT T))
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F B B B T))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT F)) (nest F F B B B)))))
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F T B) F (tri F B B) B T) (MetaClose.k3
  carry pullF pullB meet nest (tri F T B) F (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest
  eFBT F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F T B F (tri (tri F F B) B B))
  (MetaClose.k3 carry pullF pullB meet nest F (tri T B F) (Base6.glue_of carry pullF pullB meet nest F F B B B)))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri T B F) F F
  (tri B B B))) (carry _ _ F (tri B B B) (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest
  eBFT T) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F F F T) (Base6.exch_of carry
  pullF pullB meet nest eTFB T)))))))) (Base6.glue_of carry pullF pullB meet nest F (tri F F (tri F B T)) (tri B B B)
  T T))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T B F
  (tri F F (tri F B T)) (tri (tri B B B) T T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri T
  B F) F F (tri F B T) (tri (tri B B B) T T))) (MetaClose.k1 carry pullF pullB meet nest (tri F B T) (tri (tri B B B)
  T T) (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT T) (Base6.trans meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest T F F F T) (Base6.exch_of carry pullF pullB meet nest eTFB
  T))))))))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T B F (tri (tri F F (tri F B T)) (tri F B T) (tri (tri B B B)
  T T)) T)) (carry _ _ T T (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B F (Base6.glue_of
  carry pullF pullB meet nest F F (tri F B T) (tri F B T) (tri (tri B B B) T T))) (Base6.trans meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eBFT (tri (tri F B T) (tri F B T) (tri (tri B B B) T T))) (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T (tri (tri F B T) (tri F B T) (tri (tri B B B) T
  T)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T F (tri F F T) (tri (tri F B T) (tri F B
  T) (tri (tri B B B) T T)) T)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri (tri F B
  T) (tri F B T) (tri (tri B B B) T T)) T (Base6.exch_of carry pullF pullB meet nest eTFB T)) (nest F F (tri F B T)
  (tri (tri F B T) (tri F B T) (tri (tri B B B) T T)) T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (carry _ _ F T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri F B T) (tri F B T) (tri F
  B T) (tri (tri B B B) T T))) (carry _ _ F (tri (tri B B B) T T) (Base6.symm meet nest pullF h))) (Base6.trans meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F (tri F F F) (tri F F F) (tri F F F) (tri (tri B B B) T T))
  (Base6.n23 carry pullF pullB meet nest F F F F (tri (tri F F F) (tri F F F) (tri (tri B B B) T T))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (MetaClose.k3 carry pullF
  pullB meet nest F F (Base6.glue_of carry pullF pullB meet nest F F F (tri F F F) (tri (tri B B B) T T))))
  (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri F (tri F F F) (tri (tri B B B) T T))))
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest
  B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest F (tri F F F) (nest B B B T T)) (Base6.symm meet nest pullF (nest F F F F (tri B (tri B B T) T))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F F F) F B (tri
  B B T) T)) (Base6.trans meet nest pullF (carry _ _ (tri F F F) T (Base6.exch_of carry pullF pullB meet nest eFBT T))
  (Base6.n23 carry pullF pullB meet nest (tri F F F) B B (tri B T T) T)))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri F F F) B (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (nest B B T T T)) (Spine.Six.flip4FB carry pullF pullB meet nest eBTF B))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F F F) B (tri B T T) T F)) (carry _ _
  (tri F F F) F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B B T T
  T)) (Spine.Six.flip4FB carry pullF pullB meet nest eBTF B)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest B T T T F) (Base6.exch_of carry pullF pullB meet nest eBTF F)))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest (tri F F F) T T (tri T F F) F)) (Base6.trans meet nest pullF (MetaClose.k1 carry
  pullF pullB meet nest (tri T F F) F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F T
  T) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT T)))) (nest B F (tri F F T) (tri T F
  F) F)))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri F (tri F F T) (tri T F F))
  F)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri F (tri F F T) (tri T F
  F))) F)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri F (tri F
  F T) (tri T F F)))) F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (carry _ _ B F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri F (tri F F T) (tri T F
  F)))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest F F (MetaClose.k3 carry pullF pullB meet nest F F (Base6.symm meet nest
  pullF (nest F F F T (tri T F F))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F (tri
  (tri F F F) T (tri T F F)))))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F (tri F F
  F) (tri (tri F F F) T (tri T F F)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest (tri F F F) (tri F F F) (tri F F F) T (tri T F F))) (Base6.trans meet nest pullF (MetaClose.k1
  carry pullF pullB meet nest T (tri T F F) h) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest
  (tri (tri F B T) (tri F B T) (tri F B T)) T T F F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri F B T) (tri F B T) (tri F B T) T T) (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest (tri F B T) (tri F B T) (Base6.trans meet nest pullF (Spine.Six.flip4FB
  carry pullF pullB meet nest eBTF F) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F T T T
  F) (Base6.exch_of carry pullF pullB meet nest eFTB F)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest (tri F B T) (tri F B T) T T (tri T B F))))) (Base6.trans meet nest pullF (carry _ _ (tri F B T) (tri T B
  F) (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBTF F) (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest F T T T F) (Base6.exch_of carry pullF pullB meet nest eFTB F))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri F B T) T T (tri T B F) (tri T B F)))
  (MetaClose.k1 carry pullF pullB meet nest (tri T B F) (tri T B F) (Base6.trans meet nest pullF (Spine.Six.flip4FB
  carry pullF pullB meet nest eBTF F) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F T T T
  F) (Base6.exch_of carry pullF pullB meet nest eFTB F)))))))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest (tri T T (tri T B F)) (tri T B F) (tri T B F) F F) (MetaClose.k3 carry pullF pullB meet nest (tri T
  T (tri T B F)) (tri T B F) (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT T)
  (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F F F T) (Base6.exch_of carry pullF pullB
  meet nest eTFB T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest (tri T T (tri T B F)) (tri T B F) F F (tri F B T))) (carry _ _ (tri T T (tri
  T B F)) (tri F B T) (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT T) (Base6.trans
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F F F T) (Base6.exch_of carry pullF pullB meet nest
  eTFB T))))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T B F) (tri F F (tri F
  B T)) (tri F B T)) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest (tri T B F) F F (tri F B T) (tri F B T))) (MetaClose.k1 carry pullF pullB
  meet nest (tri F B T) (tri F B T) (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT
  T) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T F F F T) (Base6.exch_of carry pullF
  pullB meet nest eTFB T))))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F B T)
  (tri F B T) (tri F B T)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF h) (Base6.n23 carry pullF pullB meet nest
  (tri F F F) F F F (tri F F F))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri F F F) F
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F))) (Base6.glue_of carry pullF pullB
  meet nest F F F F (tri (tri F F F) F F))))) (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB
  eBTF eFBT eTBF meet nest (tri (tri F F F) F F)))))))))))) (Base6.symm meet nest pullF (nest B T T (tri T T (tri T T
  (tri T T (tri (tri F F F) F F)))) F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri B T T) T
  T (tri T T (tri T T (tri (tri F F F) F F))) F)) (carry _ _ (tri (tri B T T) T T) F (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T T T (tri (tri F F F) F F)))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (nest (tri (tri B T T) T T) T (tri T T T) (tri (tri F F F) F F) F))
  (Base6.symm meet nest pullF (nest (tri (tri (tri B T T) T T) T (tri T T T)) (tri F F F) F F F))) (Base6.trans meet
  nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.symm meet nest pullF (nest (tri (tri (tri B T T) T
  T) T (tri T T T)) F F F F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF
  pullB meet nest (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest T) (tri (tri (tri B T T) T T)
  T (tri T T T)))) (MetaClose.k1 carry pullF pullB meet nest T T (MetaClose.k1 carry pullF pullB meet nest T T
  (MetaClose.k1 carry pullF pullB meet nest T T (nest (tri B T T) T T T (tri T T T))))))))))) (Base6.trans meet nest
  pullF (Base6.n23 carry pullF pullB meet nest F (tri (tri (tri (tri B T T) (tri T T T) (tri T T T)) T T) T T) T T T)
  (carry _ _ F (tri T T T) (Base6.glue_of carry pullF pullB meet nest (tri (tri B T T) (tri T T T) (tri T T T)) T T T
  T)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri (tri B T T) (tri T T T) (tri T T
  T)) T (tri T T T) (tri T T T)) (Base6.trans meet nest pullF (carry _ _ F (tri T (tri T T T) (tri T T T))
  (Base6.glue_of carry pullF pullB meet nest B T T (tri T T T) (tri T T T))) (Base6.symm meet nest pullF (nest F B T
  (tri T (tri T T T) (tri T T T)) (tri T (tri T T T) (tri T T T)))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `BFF` in the three places -/
theorem p123_FFF_BFF (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri B F F) (tri B F F) (tri B F F))) :
    K (tri F F F) (tri B F F) :=
  pullF (tri B (tri B B B) (tri (tri B B B) B B)) (tri B (tri B B B) (tri B B B)) _ _ (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri B (tri B B B) (tri (tri B B B) B B)) B (tri B B
  B) (tri B B B) (tri F F F))) (Base6.symm meet nest pullF (nest (tri (tri B (tri B B B) (tri (tri B B B) B B)) B (tri
  B B B)) B B B (tri F F F)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest (tri (tri (tri B (tri B B B) (tri (tri B B B) B B)) B (tri B B B)) B B) B F F F)) (Base6.trans meet
  nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF (tri (tri B (tri B B B) (tri (tri B
  B B) B B)) B (tri B B B)))) (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T B (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B (tri B B B) (tri (tri B B B) B
  B)) B B B B)) (MetaClose.k1 carry pullF pullB meet nest B B (MetaClose.k1 carry pullF pullB meet nest B B
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B (tri B B B) (tri B B B) B B)))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF
  carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest T) (tri B (tri B B B) (tri B B B)))) (nest (tri (tri B
  (tri B B B) (tri B B B)) F F) F F F F)))) (Base6.trans meet nest pullF (nest (tri (tri B (tri B B B) (tri B B B)) F
  F) (tri F F F) F T B) (carry _ _ (tri (tri B (tri B B B) (tri B B B)) F F) B (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eBFT F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (nest (tri B (tri B B B) (tri B B B)) F F (tri (tri F B F) F F) B) (nest B (tri B B B) (tri B B B) (tri F F (tri
  (tri F B F) F F)) B)) (Base6.trans meet nest pullF (carry _ _ B B (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B B
  B) B B B (tri F F (tri (tri F B F) F F))) (Base6.glue_of carry pullF pullB meet nest B B B B (tri B B (tri F F (tri
  (tri F B F) F F))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eTBF
  eFBT eBFT eTFB eBTF eFTB meet nest (tri F F (tri (tri F B F) F F)))) (Base6.trans meet nest pullF (MetaClose.k3
  carry pullF pullB meet nest F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F (tri F F
  (tri (tri F B F) F F))))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F (tri F F F)
  (tri F F (tri (tri F B F) F F))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry
  pullF pullB meet nest (tri F F F) (tri F F F) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest
  F F (nest F B F F F)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F (tri B F F) F))))
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F F F) (tri F F F) (tri F F F) (tri B F
  F) F))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri B F F) F h) (Base6.trans meet
  nest pullF (nest (tri B F F) (tri B F F) (tri B F F) (tri B F F) F) (carry _ _ (tri B F F) F (Base6.symm meet nest
  pullF h)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest B F F
  (tri (tri F F F) (tri F F F) (tri F F F)) F) (carry _ _ B F (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F F F) F F F (tri F F
  F)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri F F F) F (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest F F F F F))) (Base6.glue_of carry pullF pullB meet nest F F F F (tri (tri
  F F F) F F))))) (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri (tri F F F) F F)))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B B B (tri B B (tri B B (tri (tri F F F) F F))) F))
  (Base6.trans meet nest pullF (carry _ _ (tri B B B) F (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest B B B B (tri (tri F F F) F F)))) (Base6.symm meet nest pullF (nest (tri B B B) (tri B B B) B (tri (tri F F
  F) F F) F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri (tri
  B B B) (tri B B B) B) (tri F F F) F F F)) (MetaClose.k1 carry pullF pullB meet nest F F (Base6.symm meet nest pullF
  (nest (tri (tri B B B) (tri B B B) B) F F F F)))) (Base6.trans meet nest pullF (Spine.Six.flip6FB carry pullF pullB
  meet nest (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest T) (tri (tri B B B) (tri B B B) B))
  (Base6.trans meet nest pullF (nest (tri (tri (tri B B B) (tri B B B) B) B B) B B B B) (MetaClose.k1 carry pullF
  pullB meet nest (tri B B B) B (nest (tri B B B) (tri B B B) B B B)))))))) (Base6.symm meet nest pullF (nest B (tri
  (tri B B B) (tri (tri B B B) B B) B) (tri B B B) B B))))))) (Base6.trans meet nest pullF (nest (tri B (tri (tri B B
  B) (tri (tri B B B) B B) B) (tri B B B)) B B B B) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
  nest (tri B B B) B (Base6.symm meet nest pullF (nest B (tri B B B) (tri (tri B B B) B B) B (tri B B B)))) (nest (tri
  B (tri B B B) (tri (tri B B B) B B)) B (tri B B B) (tri B B B) B))))) (Base6.glue_of carry pullF pullB meet nest
  (tri B (tri B B B) (tri (tri B B B) B B)) (tri B (tri B B B) (tri B B B)) B F F))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `BFT` in the three places -/
theorem p123_FFF_BFT (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri B F T) (tri B F T) (tri B F T))) :
    K (tri F F F) (tri B F T) :=
  pullF (tri B (tri B B B) (tri B B B)) (tri B (tri B B B) (tri B B B)) _ _ (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest
  (tri B (tri B B B) (tri B B B)) (tri F F F) (Base6.symm meet nest pullF (nest B B B B (tri B B B)))) (Base6.trans
  meet nest pullF (nest (tri B B B) B (tri B B B) (tri B (tri B B B) (tri B B B)) (tri F F F)) (carry _ _ (tri B B B)
  (tri F F F) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of
  carry pullF pullB meet nest B (tri B B B) B (tri B B B) (tri B B B))) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (nest (tri B (tri B B B) B) B B B (tri B B B))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest (tri (tri B (tri B B B) B) B B) B B B B)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest
  T) (tri B (tri B B B) B))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (nest (tri B
  (tri B B B) B) F F F F)) (Base6.glue_of carry pullF pullB meet nest (tri B (tri B B B) B) (tri F F F) F F F)))))))
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B B B) (tri B (tri B B B) B) (tri F F F)
  (tri F F F) (tri F F F)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri B B B) (tri B
  (tri B B B) B) (Base6.trans meet nest pullF h (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest (tri B F T) (tri B F T) B F T)) (nest B F T (tri (tri B F T) B F) T)))) (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest (tri B B B) (tri B (tri B B B) B) B (tri F T (tri (tri B F T) B
  F)) T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ (tri B B B) T (Base6.trans meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest B (tri B B B) B B (tri F T (tri (tri B F T) B F))) (Base6.trans
  meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B B (tri B B (tri F T (tri (tri B F T) B F))))
  (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri F T (tri (tri
  B F T) B F))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B B B) F F (tri F F (tri
  F F (tri F T (tri (tri B F T) B F)))) T) (MetaClose.k3 carry pullF pullB meet nest (tri B B B) F (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F
  (tri F F (tri F T (tri (tri B F T) B F))) T) (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest
  pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F T (tri (tri B F T) B F)) T) (MetaClose.k3 carry pullF
  pullB meet nest F F (Base6.n23 carry pullF pullB meet nest F F T (tri (tri B F T) B F) T))))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri T (tri
  (tri B F T) B F) T))) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (MetaClose.k3 carry
  pullF pullB meet nest T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri (tri B F T)
  B F) T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri T T (tri (tri B F T) B F))
  T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest T T T (tri T T (tri T T (tri (tri B F T) B F))) T)) (carry _ _ T T (Base6.symm meet nest pullF
  (ThmEN.lapF carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest (tri (tri B F T) B F))))) (Base6.trans meet
  nest pullF (Base6.n23 carry pullF pullB meet nest T B B (tri B B (tri B B (tri (tri B F T) B F))) T) (MetaClose.k3
  carry pullF pullB meet nest T B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B
  (tri (tri B F T) B F)) T) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans
  meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri (tri B F T) B F) T) (MetaClose.k3 carry pullF
  pullB meet nest B B (Base6.trans meet nest pullF (carry _ _ B T (nest B F T B F)) (Base6.n23 carry pullF pullB meet
  nest B B (tri F T B) F T))))) (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF
  eFTB meet nest (tri (tri F T B) F T)))))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest (tri B B B) F T B (tri F F (tri F F (tri F F (tri (tri F T B) F T)))))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B B B) (tri F T B) F F
  (tri F F (tri F F (tri (tri F T B) F T))))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest
  (tri (tri B B B) (tri F T B) F) F F F (tri F F (tri (tri F T B) F T)))))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest (tri (tri (tri B B B) (tri F T B) F) F F) F F F (tri (tri F T B) F T))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri (tri (tri B B B) (tri F T B) F) F
  F) F F) F (tri F T B) F T)) (MetaClose.k1 carry pullF pullB meet nest F T (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest
  (tri (tri (tri (tri B B B) (tri F T B) F) F F) F F) F F T B)) (MetaClose.k1 carry pullF pullB meet nest T B
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF
  carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest T) (tri (tri B B B) (tri F T B) F))) (Base6.trans meet
  nest pullF (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
  pullB meet nest T T (Base6.trans meet nest pullF (nest (tri B B B) (tri F T B) F T T) (nest B B B (tri (tri F T B) F
  T) T))) (nest B (tri B B (tri (tri F T B) F T)) T T T))) (nest B (tri (tri B B (tri (tri F T B) F T)) T T) T T
  T))))) (Base6.trans meet nest pullF (nest B (tri (tri (tri B B (tri (tri F T B) F T)) T T) T T) T T B) (carry _ _ B
  B (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eFTB eBTF
  eTBF eFBT eTFB eBFT meet nest T) (tri B B (tri (tri F T B) F T))))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (nest B (tri (tri (tri B B (tri (tri F T B) F T)) B B) B B) B B B))
  (MetaClose.k1 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B (tri
  (tri B B (tri (tri F T B) F T)) B B) B B B)) (MetaClose.k1 carry pullF pullB meet nest B B (Base6.symm meet nest
  pullF (nest B (tri B B (tri (tri F T B) F T)) B B B)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest
  T) (tri B (tri B B (tri (tri F T B) F T)) B))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
  nest F F (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (nest B (tri B B (tri (tri F T
  B) F T)) B F F)) (nest B (tri (tri B B (tri (tri F T B) F T)) B F) F F F))) (nest B (tri (tri (tri B B (tri (tri F T
  B) F T)) B F) F F) F F F)))))))) (Base6.trans meet nest pullF (nest B (tri (tri (tri (tri B B (tri (tri F T B) F T))
  B F) F F) F F) F F T) (Base6.trans meet nest pullF (carry _ _ B T (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB
  eBFT eTFB eFTB eBTF eFBT eTBF meet nest T) (tri (tri B B (tri (tri F T B) F T)) B F))) (MetaClose.k1 carry pullF
  pullB meet nest T T (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet
  nest pullF (nest (tri B B (tri (tri F T B) F T)) B F T T) (Base6.trans meet nest pullF (nest B B (tri (tri F T B) F
  T) (tri B F T) T) (carry _ _ B T (Base6.trans meet nest pullF (carry _ _ B (tri B F T) (Base6.glue_of carry pullF
  pullB meet nest F T B F T)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B F T (tri B F T) (tri B
  F T))) (Base6.symm meet nest pullF h))))))) (Base6.trans meet nest pullF (nest B (tri (tri F F F) (tri F F F) (tri F
  F F)) T T T) (carry _ _ B T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest (tri F F F) (tri F F F) (tri F F F) T T) (Base6.n23 carry pullF pullB meet nest (tri F F F) F F F
  (tri (tri F F F) T T))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F (tri F F
  (tri (tri F F F) T T))) (Base6.trans meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB
  meet nest (tri (tri F F F) T T)) (MetaClose.k3 carry pullF pullB meet nest B B (MetaClose.k3 carry pullF pullB meet
  nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B
  (nest F F F T T)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B F (tri F F T) T)))
  (Base6.trans meet nest pullF (carry _ _ B T (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  eBFT T) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T T)))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest B F (tri F F T) T T)) (MetaClose.k1 carry pullF pullB meet nest T T
  (Base6.exch_of carry pullF pullB meet nest eBFT T))))))))))))))) (Base6.trans meet nest pullF (nest B (tri B B (tri
  B B (tri (tri F F (tri F T T)) T T))) T T T) (Base6.trans meet nest pullF (carry _ _ B T (Base6.trans meet nest
  pullF (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B B B (tri (tri F F (tri F T T)) T T))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B (tri B B B) (tri F F (tri F T T)) T T))
  (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest
  B (tri B B B) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F T T))) (Base6.symm meet
  nest pullF (Base6.glue_of carry pullF pullB meet nest B (tri B B B) (tri F F F) T T))))))) (Spine.Six.flip6FB carry
  pullF pullB meet nest (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest T) (tri B (tri B B B)
  (tri F F F))))) (Base6.n23 carry pullF pullB meet nest B (tri (tri (tri B (tri B B B) (tri F F F)) F F) F F) F F
  T))))) (Base6.symm meet nest pullF (nest B B (tri (tri (tri B (tri B B B) (tri F F F)) F F) F F) (tri F F T) T)))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri F F T) T
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans
  meet nest pullF (nest (tri B (tri B B B) (tri F F F)) F F F F) (Base6.trans meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest B (tri B B B) (tri F F F) (tri F F F) F) (Base6.n23 carry pullF pullB meet nest B B B B (tri
  (tri F F F) (tri F F F) F))))) (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF
  eFTB meet nest (tri (tri F F F) (tri F F F) F)))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet
  nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest F F F F (tri (tri F F F) (tri F F F) F))) (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F (tri F F F) (tri F F F) (tri F F F) F))) (Base6.trans meet nest pullF (carry _ _ F F h)
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri B F T) (tri B F T) (tri B F T) F)
  (Base6.n23 carry pullF pullB meet nest F B F T (tri (tri B F T) (tri B F T) F)))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB (tri F T (tri (tri B F T) (tri B F T)
  F)))) (MetaClose.k3 carry pullF pullB meet nest T F (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT (tri (tri B
  F T) (tri B F T) F))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B F F F (tri (tri B F
  T) (tri B F T) F)))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri B F F) F (nest B F
  T (tri B F T) F)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
  nest (tri B F F) F B (tri F T (tri B F T)) F)) (MetaClose.k1 carry pullF pullB meet nest (tri F T (tri B F T)) F
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB B)))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ (tri (tri B T F) F F) F (Base6.symm meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest F T B F T))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri (tri B T
  F) F F) (tri F T B) F T F) (nest (tri B T F) F F (tri F T B) (tri F T F)))) (Base6.trans meet nest pullF (carry _ _
  (tri B T F) (tri F T F) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
  meet nest eBFT B)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
  nest B F F F B)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB B))))) (Base6.trans
  meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B T F) (tri B T F) F F (tri F T F)) (MetaClose.k3 carry
  pullF pullB meet nest (tri B T F) (tri B T F) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
  eBFT F)))))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri T F (tri (tri B T F) (tri B T
  F) (tri B F (tri F F F)))) F F T T)) (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T F (tri B T F) (tri B T F) (tri B F (tri F F F))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T (tri F (tri B
  T F) (tri B T F)) B F (tri F F F))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri T
  (tri F (tri B T F) (tri B T F)) B) F F F F))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest
  T) (tri T (tri F (tri B T F) (tri B T F)) B))) (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T T (nest
  T (tri F (tri B T F) (tri B T F)) B T T)) (nest T (tri (tri F (tri B T F) (tri B T F)) B T) T T T)) (Base6.trans
  meet nest pullF (carry _ _ T T (Spine.Six.flip4FB carry pullF pullB meet nest eBTF (tri F (tri B T F) (tri B T F))))
  (Base6.symm meet nest pullF (nest T (tri (tri F (tri B T F) (tri B T F)) T T) T F T)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F T (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (nest T (tri F (tri B T F) (tri B T F)) T T T)) (Base6.trans meet nest
  pullF (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T
  F (tri B T F) (tri B T F) T)) (Base6.symm meet nest pullF (nest (tri T F (tri B T F)) B T F T)))) (Spine.Six.flip4FB
  carry pullF pullB meet nest eFTB (tri (tri T F (tri B T F)) B T)))) (Base6.trans meet nest pullF (MetaClose.k1 carry
  pullF pullB meet nest T B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eBTF (tri T F (tri B T F))) (Base6.glue_of carry pullF pullB meet
  nest (tri T F (tri B T F)) T T T F)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T (tri T
  T F) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F B T F))) (Base6.glue_of carry pullF
  pullB meet nest T (tri F B T) F T (tri T T F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest T (tri F B T) (Base6.exch_of carry pullF pullB meet nest eFTB F))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri F B T) T T (tri T B F)))) (Base6.trans
  meet nest pullF (carry _ _ T (tri T B F) (Spine.Six.flip4FB carry pullF pullB meet nest eBTF F)) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (nest T (tri F T T) T F (tri T B F))) (MetaClose.k1 carry pullF pullB meet
  nest F (tri T B F) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T F T T T)) (Spine.Six.flip4FB
  carry pullF pullB meet nest eFTB T)))))))) (Base6.trans meet nest pullF (nest (tri (tri T T T) T B) F (tri T B F) T
  B) (carry _ _ (tri (tri T T T) T B) B (Base6.n23 carry pullF pullB meet nest F T B F T)))))) (Base6.glue_of carry
  pullF pullB meet nest (tri (tri T T T) T B) (tri F T (tri B F T)) B F T)) (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri T T T) T B (tri F T (tri B F T)) (tri B F T)) (MetaClose.k3 carry
  pullF pullB meet nest (tri T T T) T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B F T (tri B F T)
  (tri B F T))) (Base6.symm meet nest pullF h))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri T T T) T (tri (tri F F F) (tri F F F) (tri F F F)) T T)
  (MetaClose.k3 carry pullF pullB meet nest (tri T T T) T (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri F F F) (tri F F F) (tri F F F) T T) (Base6.n23 carry pullF pullB
  meet nest (tri F F F) F F F (tri (tri F F F) T T))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest F F F F (tri F F (tri (tri F F F) T T))) (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eBFT
  eTFB eFTB eBTF eFBT eTBF meet nest (tri (tri F F F) T T))))))) (Base6.trans meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest T T T T (tri T T (tri T T (tri T T (tri (tri F F F) T T))))) (Base6.symm meet nest pullF
  (ThmEN.lapF carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest (tri T T (tri T T (tri (tri F F F) T
  T))))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest B B (tri B B (tri B B (tri T T (tri T T
  (tri (tri F F F) T T))))) T T) (carry _ _ B T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (carry _ _ B T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B B (tri T T
  (tri T T (tri (tri F F F) T T)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B B (tri B B B)
  (tri T T (tri T T (tri (tri F F F) T T))) T)) (Base6.symm meet nest pullF (nest (tri B B (tri B B B)) T T (tri T T
  (tri (tri F F F) T T)) T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest (tri (tri B B (tri B B B)) T T) T T (tri (tri F F F) T T) T)) (Base6.symm meet nest pullF (nest (tri (tri (tri
  B B (tri B B B)) T T) T T) (tri F F F) T T T))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
  nest T T (Base6.symm meet nest pullF (nest (tri (tri (tri B B (tri B B B)) T T) T T) F F F T))) (Spine.Six.flip4FB
  carry pullF pullB meet nest eFTB (tri (tri (tri (tri B B (tri B B B)) T T) T T) F F))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T B (nest
  (tri (tri (tri B B (tri B B B)) T T) T T) F F T T)) (nest (tri (tri (tri B B (tri B B B)) T T) T T) (tri F F T) T T
  B)) (Base6.trans meet nest pullF (carry _ _ (tri (tri (tri B B (tri B B B)) T T) T T) B (Base6.trans meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eFTB F) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest F T T T B) (Base6.exch_of carry pullF pullB meet nest eFTB B)))) (Base6.symm meet nest pullF (nest (tri
  (tri (tri B B (tri B B B)) T T) T T) T T (tri T B B) B)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest (tri T B B) B (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF
  pullB meet nest (ThmEN.lapF carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest T) (tri B B (tri B B B)))))
  (Base6.symm meet nest pullF (nest (tri (tri (tri (tri B B (tri B B B)) B B) B B) B B) T B B B))) (Base6.trans meet
  nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF (tri (tri (tri (tri B B (tri B B B)) B B) B B) B B))
  (MetaClose.k1 carry pullF pullB meet nest B F (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest B B (nest (tri (tri B B (tri B B B)) B B) B B B B)) (Base6.glue_of carry
  pullF pullB meet nest (tri (tri B B (tri B B B)) B B) (tri B B B) B B B)) (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri B B (tri B B B)) B B (tri B B B) (tri B B B)) (Base6.trans meet nest
  pullF (MetaClose.k1 carry pullF pullB meet nest B (tri B (tri B B B) (tri B B B)) (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest B B B B B))) (nest (tri B B B) B B B (tri B (tri B B B) (tri B B
  B))))))))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri (tri B B B) (tri B B B)
  (tri B (tri B B B) (tri B B B))) B F T) (Base6.symm meet nest pullF (nest B (tri B B B) (tri B B B) (tri B (tri B B
  B) (tri B B B)) (tri B F T))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `BBF` in the three places -/
theorem p123_FFF_BBF (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri B B F) (tri B B F) (tri B B F))) :
    K (tri F F F) (tri B B F) :=
  pullF (tri B (tri B B B) (tri (tri B B B) B B)) (tri B (tri B B B) (tri B B B)) _ _ (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri B (tri B B B) (tri
  (tri B B B) B B)) B (tri B B B) (tri B B B) (tri F F F))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest (tri (tri B (tri B B B) (tri (tri B B B) B B)) B (tri B B B)) (tri B B B) F F F))) (Base6.trans meet nest
  pullF (carry _ _ (tri (tri B (tri B B B) (tri (tri B B B) B B)) B (tri B B B)) F (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B B F F) (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eTBF F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest T B B B F)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF
  pullB meet nest eTBF T))))) (MetaClose.k1 carry pullF pullB meet nest (tri (tri T T B) B B) F (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B
  (tri B B B) (tri (tri B B B) B B)) B B B B)) (MetaClose.k1 carry pullF pullB meet nest B B (MetaClose.k1 carry pullF
  pullB meet nest B B (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B (tri B B B) (tri B B B)
  B B))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest
  (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest T) (tri B (tri B B B) (tri B B B)))) (nest
  (tri (tri B (tri B B B) (tri B B B)) F F) F F F F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest (tri (tri (tri B (tri B B B) (tri B B B)) F F) (tri F F F) F) (tri T T B) B B F))
  (MetaClose.k1 carry pullF pullB meet nest B F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (nest (tri (tri (tri B (tri B B B) (tri B B B)) F F) (tri F F F) F) T T B B)) (MetaClose.k1 carry
  pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (nest (tri (tri B (tri B B B) (tri B B B)) F F) (tri F F F) F T T) (Base6.trans meet nest pullF (carry _ _ (tri (tri
  B (tri B B B) (tri B B B)) F F) T (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT
  F))) (Base6.symm meet nest pullF (nest (tri (tri B (tri B B B) (tri B B B)) F F) (tri F B F) F F T)))) (Base6.trans
  meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F T (Base6.symm meet nest pullF (nest (tri (tri B (tri B B
  B) (tri B B B)) F F) F B F F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry
  pullF pullB meet nest eBFT (tri (tri (tri B (tri B B B) (tri B B B)) F F) F B))) (MetaClose.k1 carry pullF pullB
  meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1
  carry pullF pullB meet nest B F (nest (tri B (tri B B B) (tri B B B)) F F F B)) (nest (tri B (tri B B B) (tri B B
  B)) (tri F F F) B B F)) (Base6.trans meet nest pullF (nest B (tri B B B) (tri B B B) (tri (tri F F F) B B) F) (carry
  _ _ B F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B B B)
  B B B (tri (tri F F F) B B)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B B B (tri B
  B (tri (tri F F F) B B))) (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB
  meet nest (tri (tri F F F) B B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry
  pullF pullB meet nest F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F (tri (tri F F
  F) B B)))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F (tri F F F) (tri (tri F F F)
  B B)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F F
  F) (tri F F F) (tri F F F) B B)) (MetaClose.k1 carry pullF pullB meet nest B B h))))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri (tri B B F) (tri B B F) (tri B B F)) B B
  F) (Base6.n23 carry pullF pullB meet nest B (tri B B F) (tri B B F) (tri B B F) (tri B B F))) (Base6.trans meet nest
  pullF (MetaClose.k3 carry pullF pullB meet nest B (tri B B F) (Base6.symm meet nest pullF h)) (Base6.symm meet nest
  pullF (nest B B B F (tri (tri F F F) (tri F F F) (tri F F F))))))))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (nest (tri B B B) F (tri (tri F F F) (tri F F F) (tri F F F)) F F) (Base6.trans meet nest pullF
  (carry _ _ (tri B B B) F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
  nest F (tri F F F) (tri F F F) (tri F F F) F) (Base6.n23 carry pullF pullB meet nest F F F F (tri (tri F F F) (tri F
  F F) F))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (MetaClose.k3 carry pullF pullB
  meet nest F F (Base6.glue_of carry pullF pullB meet nest F F F (tri F F F) F))) (Base6.trans meet nest pullF
  (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri F (tri F F F) F)) (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest B B B B (tri B B (tri F (tri F F F) F)))))))) (Base6.symm meet nest
  pullF (nest (tri B B B) B (tri B B B) (tri B B (tri F (tri F F F) F)) F)))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri (tri B B B) B (tri B B B)) B B (tri F (tri F F
  F) F) F)) (Base6.symm meet nest pullF (nest (tri (tri (tri B B B) B (tri B B B)) B B) F (tri F F F) F F)))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri (tri (tri B B B) B (tri B B B)) B B) F F F F))) (Spine.Six.flip6FB
  carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest T) (tri (tri (tri
  B B B) B (tri B B B)) B B)))))))) (Base6.trans meet nest pullF (nest (tri (tri (tri (tri (tri B B B) B (tri B B B))
  B B) B B) B B) B B B B) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri B B B) B
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (MetaClose.k1 carry pullF pullB meet nest
  B B (MetaClose.k1 carry pullF pullB meet nest B B (nest B B B B (tri B B B))))) (Base6.glue_of carry pullF pullB
  meet nest (tri (tri B (tri B B B) (tri B B B)) B B) B B B B))) (nest (tri (tri B (tri B B B) (tri B B B)) B B) B
  (tri B B B) (tri B B B) B)))))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri B
  (tri B B B) (tri B B B)) B B) (tri B (tri B B B) (tri B B B)) B B F) (MetaClose.k1 carry pullF pullB meet nest (tri
  B (tri B B B) (tri B B B)) (tri B B F) (Base6.glue_of carry pullF pullB meet nest B (tri B B B) (tri B B B) B B)))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `BBB` in the three places -/
theorem p123_FFF_BBB (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri B B B) (tri B B B) (tri B B B))) :
    K (tri F F F) (tri B B B) :=
  pullF (tri F F F) (tri F F F) _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF h (Base6.trans meet nest
  pullF (Base6.n23 carry pullF pullB meet nest (tri B B B) B B B (tri B B B)) (Base6.glue_of carry pullF pullB meet
  nest B B B B (tri B B (tri B B B))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (ThmEN.lapF carry
  pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri B B B))) (Base6.trans meet nest pullF (MetaClose.k3 carry
  pullF pullB meet nest F F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F (tri B B B))))
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F (tri F F F) (tri B B B))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `BBT` in the three places -/
theorem p123_FFF_BBT (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri B B T) (tri B B T) (tri B B T))) :
    K (tri F F F) (tri B B T) :=
  pullF (tri (tri T T T) T T) (tri T (tri (tri T T T) T T) (tri (tri T T T) T T)) _ _ (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ (tri (tri T T T) T
  T) (tri F F F) (MetaClose.k3 carry pullF pullB meet nest T (tri (tri T T T) T T) (nest T T T T T))) (Base6.trans
  meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri (tri T T T) T T) T (tri (tri T T T) T T) (tri T (tri T T
  T) T) (tri F F F)) (MetaClose.k3 carry pullF pullB meet nest (tri (tri T T T) T T) T (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri (tri T T T) T
  T) (tri T (tri T T T) T) F F F)) (carry _ _ (tri (tri T T T) T T) F (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (nest T (tri T T T) T F F) (carry _ _ T F (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eBTF T)) (nest T B T T T)))) (Base6.trans meet nest pullF (Base6.n23
  carry pullF pullB meet nest T T (tri B T T) T F) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.symm meet nest
  pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBTF B))))))) (Base6.trans meet nest pullF (nest (tri T T T) T
  T (tri T T (tri (tri B B T) T T)) F) (Base6.trans meet nest pullF (nest T T T (tri T T (tri T T (tri (tri B B T) T
  T))) F) (carry _ _ T F (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri (tri B B T) T
  T))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest (tri (tri T T T) T T) T T (tri F F (tri F F (tri F F (tri (tri B B T) T T)))) F)) (nest (tri T
  T T) T T (tri T T (tri F F (tri F F (tri F F (tri (tri B B T) T T))))) F)) (Base6.trans meet nest pullF (nest T T T
  (tri T T (tri T T (tri F F (tri F F (tri F F (tri (tri B B T) T T)))))) F) (carry _ _ T F (Base6.trans meet nest
  pullF (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri F F (tri F F (tri F F (tri (tri B B
  T) T T))))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F F F F (tri F F (tri F F (tri F F (tri (tri B B T) T T)))))) (Base6.trans meet nest pullF (MetaClose.k3
  carry pullF pullB meet nest F (tri F F F) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F (tri (tri B B T) T T)))) (Base6.symm meet
  nest pullF (Base6.glue_of carry pullF pullB meet nest F F F (tri F F F) (tri (tri B B T) T T))))) (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F (tri F F F) (tri F F F) (tri F F F) (tri (tri B B T) T T)))))
  (Base6.trans meet nest pullF (carry _ _ F (tri (tri B B T) T T) h) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F (tri (tri B B T) (tri B B T) (tri B B T)) (tri B B T) T T))
  (carry _ _ F T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri B B T) (tri B B T) (tri B B T)
  (tri B B T) T) (Base6.trans meet nest pullF (carry _ _ (tri B B T) T (Base6.symm meet nest pullF h)) (Base6.symm
  meet nest pullF (nest (tri B B T) (tri F F F) (tri F F F) (tri F F F) T)))) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (nest (tri (tri B B T) (tri F F F) (tri F F F)) F F F T)) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT (tri (tri B B T) (tri F F F) (tri F F F))))
  (nest (tri (tri B B T) (tri F F F) (tri F F F)) B F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.n23 carry pullF pullB meet nest F (tri (tri B B T) (tri F F F) (tri F F F)) (tri B F F) F T)
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F (tri (tri B B T) (tri F F F) (tri F F F))
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B))) (Base6.n23 carry pullF pullB
  meet nest F (tri B B T) (tri F F F) (tri F F F) (tri (tri B B F) F F)))) (Base6.trans meet nest pullF (MetaClose.k3
  carry pullF pullB meet nest F (tri B B T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry
  pullF pullB meet nest (tri F F F) F F F (tri (tri B B F) F F)) (Base6.glue_of carry pullF pullB meet nest F F F F
  (tri F F (tri (tri B B F) F F)))) (Base6.trans meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB
  eBTF eFTB meet nest (tri (tri B B F) F F)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B
  B (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet
  nest B B (nest B B F F F)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest B B B (tri B F F) F)) (carry _ _ B F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest eTBF F))))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B B (tri B (tri T B (tri B
  B F)) F))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B T (tri B (tri B B B) (tri B
  (tri T B (tri B B F)) F))) (MetaClose.k3 carry pullF pullB meet nest F B (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest B T B (tri B B B) (tri B (tri T B (tri B B F)) F))) (carry _
  _ B (tri B (tri T B (tri B B F)) F) (Base6.exch_of carry pullF pullB meet nest eTBF B))))))))) (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest F F F B (tri B (tri B B (tri B F B)) (tri B (tri T B (tri B B F))
  F)))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T F (tri F F
  B) (tri B (tri B B (tri B F B)) (tri B (tri T B (tri B B F)) F)) F)) (Base6.trans meet nest pullF (MetaClose.k1
  carry pullF pullB meet nest (tri B (tri B B (tri B F B)) (tri B (tri T B (tri B B F)) F)) F (Base6.exch_of carry
  pullF pullB meet nest eTFB B)) (carry _ _ (tri F F (tri F B B)) F (Base6.n23 carry pullF pullB meet nest B B B (tri
  B F B) (tri B (tri T B (tri B B F)) F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest F F (tri
  F B B) (tri B B (tri B (tri B F B) (tri B (tri T B (tri B B F)) F))) F) (carry _ _ F F (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F F B B (tri B B (tri B (tri B F B) (tri B (tri T B (tri B B F)) F)))) (MetaClose.k3 carry pullF pullB
  meet nest F F (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (MetaClose.k3 carry pullF
  pullB meet nest B B (Base6.n23 carry pullF pullB meet nest B B F B (tri B (tri T B (tri B B F)) F)))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest
  (tri F B (tri B (tri T B (tri B B F)) F)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F
  F (tri F F (tri F B (tri B (tri T B (tri B B F)) F))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest F F F (tri F F F) (tri F F (tri F B (tri B (tri T B (tri B B F)) F)))))
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri F F F) (tri F F F) (Base6.symm meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest F F F B (tri B (tri T B (tri B B F)) F)))) (Base6.symm meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest (tri F F F) (tri F F F) (tri F F F) B (tri B (tri T B (tri B B F))
  F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B (tri B
  (tri T B (tri B B F)) F) h) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri (tri B B T)
  (tri B B T) (tri B B T)) B (Base6.n23 carry pullF pullB meet nest B T B (tri B B F) F)) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest (tri (tri B B T) (tri B B T) (tri B B T)) B B T (tri B (tri B B F) F)))))
  (Base6.trans meet nest pullF (nest (tri B B T) (tri B B T) (tri B B T) (tri B B T) (tri B (tri B B F) F))
  (Base6.trans meet nest pullF (carry _ _ (tri B B T) (tri B (tri B B F) F) (Base6.symm meet nest pullF h)) (Base6.n23
  carry pullF pullB meet nest (tri B B T) (tri F F F) (tri F F F) (tri F F F) (tri B (tri B B F) F)))))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest B B T (tri F F F) (tri (tri F F F)
  (tri F F F) (tri B (tri B B F) F))) (carry _ _ B (tri (tri F F F) (tri F F F) (tri B (tri B B F) F)) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest
  B T F F F)) (Spine.Six.flip4FB carry pullF pullB meet nest eTFB B)) (Base6.trans meet nest pullF (Base6.glue_of
  carry pullF pullB meet nest B F F F B) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT
  B) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F T B))))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest B F (tri F F T) B (tri (tri F F F) (tri F F F) (tri B (tri B B F) F))))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B (tri (tri F F F) (tri F F F) (tri B (tri B
  B F) F)) (Base6.exch_of carry pullF pullB meet nest eBFT T)) (MetaClose.k3 carry pullF pullB meet nest (tri F F (tri
  F T T)) B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F F F) F F F (tri B (tri B B F)
  F)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F (tri F F (tri B (tri B B F) F)))
  (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri B (tri B B F) F)))))))) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri
  F F (tri F T T)) B B B (tri B B (tri B B (tri B (tri B B F) F))))) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri F F (tri F T T)) B B) B B B (tri B B (tri B (tri B B
  F) F)))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri (tri F F (tri F T T)) B B)
  B B) B B B (tri B (tri B B F) F))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest (tri (tri (tri (tri F F (tri F T T)) B B) B B) B B) B B (tri B B F) F)) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest (tri (tri (tri (tri (tri F F (tri F T T)) B B) B B) B B) B B) B B F F))
  (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest
  T) (tri (tri (tri F F (tri F T T)) B B) B B))) (MetaClose.k1 carry pullF pullB meet nest F F (nest (tri (tri (tri F
  F (tri F T T)) B B) B B) F F F F))))))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F
  (tri (tri (tri (tri (tri F F (tri F T T)) B B) B B) (tri F F F) F) F F) F F F) (carry _ _ F (tri F F F)
  (Base6.glue_of carry pullF pullB meet nest (tri (tri (tri F F (tri F T T)) B B) B B) (tri F F F) F F F))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F (tri (tri (tri F F (tri F T T)) B B) B B) (tri F F F) (tri F F F) (tri F F F)) (Base6.trans meet nest
  pullF (MetaClose.k3 carry pullF pullB meet nest F (tri (tri (tri F F (tri F T T)) B B) B B) (Base6.trans meet nest
  pullF h (Base6.glue_of carry pullF pullB meet nest B B T (tri B B T) (tri B B T)))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F (tri (tri (tri F F (tri F T T)) B B) B B) B B (tri T (tri B B T) (tri B B
  T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ F (tri T (tri B B T) (tri B B T))
  (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest
  T) (tri F F (tri F T T)))) (Base6.n23 carry pullF pullB meet nest F (tri (tri (tri F F (tri F T T)) T T) T T) T T
  (tri T (tri B B T) (tri B B T)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F (tri (tri F
  F (tri F T T)) T T) T T (tri T T (tri T (tri B B T) (tri B B T)))) (Base6.n23 carry pullF pullB meet nest F (tri F F
  (tri F T T)) T T (tri T T (tri T T (tri T (tri B B T) (tri B B T)))))))) (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F T T) (tri T T (tri T T (tri T T (tri T (tri B B
  T) (tri B B T)))))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F F T T (tri T T (tri T T (tri T T (tri T (tri B B T) (tri B B
  T)))))) (MetaClose.k3 carry pullF pullB meet nest F F (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (tri T T (tri T (tri B B T) (tri B B T))))))) (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB
  eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri F F (tri F F (tri T T (tri T (tri B B T) (tri B B T)))))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T
  (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest
  T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F
  (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest T T (Base6.symm meet nest pullF (nest T B B T (tri B B T)))) (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T B B) T (tri B B
  T))) (MetaClose.k1 carry pullF pullB meet nest T (tri B B T) (Base6.symm meet nest pullF (Base6.exch_of carry pullF
  pullB meet nest eFTB B))))) (Base6.trans meet nest pullF (nest F T (tri T T B) T (tri B B T)) (Base6.trans meet nest
  pullF (carry _ _ F (tri B B T) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T B T)
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB T)))) (Base6.n23 carry pullF pullB meet
  nest F F T (tri T T T) (tri B B T))))))) (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB
  eBTF eFBT eTBF meet nest (tri T (tri T T T) (tri B B T))))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest T T (MetaClose.k3 carry pullF pullB meet nest T T (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest T T T (tri T T T) (tri B B T))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest T T T T (tri T (tri T T (tri T T T)) (tri B B T)))) (Base6.symm meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest (tri T T T) T T (tri T T (tri T T T)) (tri B B T))))))) (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri (tri T T T) T T) (tri T T (tri T T T)) (tri B B
  T)))))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T T T (tri T (tri T (tri (tri T T
  T) T T) (tri T T (tri T T T))) (tri B B T))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri T T T) T T (tri T (tri (tri T T T) T T) (tri T T (tri T T T))) (tri
  B B T))) (carry _ _ (tri (tri T T T) T T) (tri B B T) (MetaClose.k3 carry pullF pullB meet nest T (tri (tri T T T) T
  T) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T T T T)))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `BTF` in the three places -/
theorem p123_FFF_BTF (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri B T F) (tri B T F) (tri B T F))) :
    K (tri F F F) (tri B T F) :=
  pullF (tri B (tri B B B) (tri B B B)) (tri B (tri B B B) (tri (tri B B B) B B)) _ _ (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri B (tri B B B) (tri
  B B B)) B (tri B B B) (tri (tri B B B) B B) (tri F F F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest (tri (tri B (tri B B B) (tri B B B)) B (tri B B B)) (tri B B B) B B (tri F F F))) (MetaClose.k1 carry pullF
  pullB meet nest B (tri F F F) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri (tri B (tri B B B)
  (tri B B B)) B (tri B B B)) B B B B)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B B
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri B (tri B B B) (tri B B B)) B B B B))) (Base6.symm meet nest pullF
  (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest
  T) (tri B (tri B B B) (tri B B B)))))) (nest (tri (tri (tri B (tri B B B) (tri B B B)) F F) F F) F F B B))))))
  (Base6.trans meet nest pullF (nest (tri (tri (tri B (tri B B B) (tri B B B)) F F) F F) (tri F F B) B B (tri F F F))
  (Base6.trans meet nest pullF (carry _ _ (tri (tri (tri B (tri B B B) (tri B B B)) F F) F F) (tri F F F)
  (Spine.Six.flip4FB carry pullF pullB meet nest eFBT F)) (MetaClose.k1 carry pullF pullB meet nest (tri (tri F B B) B
  T) (tri F F F) (nest (tri B (tri B B B) (tri B B B)) F F F F))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (nest (tri B (tri B B B) (tri B B B)) (tri F F F) F (tri (tri F B B) B T) (tri F F F)) (Base6.trans meet
  nest pullF (nest B (tri B B B) (tri B B B) (tri (tri F F F) F (tri (tri F B B) B T)) (tri F F F)) (carry _ _ B (tri
  F F F) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest (tri B B B) B B B (tri (tri F F F) F (tri (tri F B B) B T))) (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest B B B B (tri B B (tri (tri F F F) F (tri (tri F B B) B T)))) (Base6.symm
  meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri (tri F F F) F (tri (tri F
  B B) B T)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F
  F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F (tri (tri F F F) F (tri (tri F B B) B
  T))))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F (tri F F F) (tri (tri F F F) F
  (tri (tri F B B) B T))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest (tri F F F) (tri F F F) (tri F F F) F (tri (tri F B B) B T))) (MetaClose.k1 carry pullF pullB meet nest F
  (tri (tri F B B) B T) h)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest (tri (tri B T F) (tri B T F) (tri B T F)) F (nest F B B B T))
  (Base6.glue_of carry pullF pullB meet nest (tri B T F) (tri B T F) (tri B T F) F (tri F (tri B B B) T)))
  (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri B T F) (tri B T F) (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri
  B T F) F F (tri B B B) T)) (MetaClose.k1 carry pullF pullB meet nest (tri B B B) T (Base6.trans meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eTFB B) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest B F F F B) (Base6.exch_of carry pullF pullB meet nest eBFT B))))) (Base6.trans meet nest pullF (nest F F
  (tri F T B) (tri B B B) T) (Base6.trans meet nest pullF (carry _ _ F T (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F (tri F T B) B B B)) (carry _ _ F B (Base6.trans meet nest pullF
  (Spine.Six.flip4FB carry pullF pullB meet nest eTBF F) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest F B B B F) (Base6.exch_of carry pullF pullB meet nest eFBT F)))))) (Base6.n23 carry pullF pullB meet nest
  F F (tri B B (tri B T F)) B T))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B T F)
  (tri B T F) F F (tri (tri B B (tri B T F)) B T))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry
  _ _ (tri B T F) (tri (tri B B (tri B T F)) B T) (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB
  meet nest eTFB B) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B F F F B) (Base6.exch_of
  carry pullF pullB meet nest eBFT B)))) (Base6.symm meet nest pullF (nest (tri B T F) F F (tri F T B) (tri (tri B B
  (tri B T F)) B T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
  (tri (tri B T F) F F) (tri F T B) (tri B B (tri B T F)) B T)) (carry _ _ (tri (tri B T F) F F) T (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (nest (tri F T B) B B (tri B T F) B)) (MetaClose.k1 carry pullF pullB meet
  nest (tri B T F) B (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF F) (Base6.trans
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest F B B B F) (Base6.exch_of carry pullF pullB meet nest
  eFBT F))))))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest B (tri (tri (tri B T F) F F) (tri (tri B B (tri B T F)) (tri B T F) B) T) F F F)) (carry
  _ _ B F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (nest (tri (tri B T F) F F) (tri (tri B B (tri B T F)) (tri B T F) B) T F F) (carry _ _ (tri (tri B T F)
  F F) F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B B (tri B T F)) (tri B T F) B T
  F) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B T F) (tri B T F) (tri B T F))
  (MetaClose.k3 carry pullF pullB meet nest B B (Base6.symm meet nest pullF h)))))) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest (tri B B (tri (tri F F F) (tri F F F) (tri F F F))) F (Spine.Six.flip4FB
  carry pullF pullB meet nest eTFB B)) (Base6.n23 carry pullF pullB meet nest (tri (tri B F F) F B) B B (tri (tri F F
  F) (tri F F F) (tri F F F)) F))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest (tri B F F) F B B (tri B (tri (tri F F F) (tri F F F) (tri F F F)) F)) (MetaClose.k3 carry
  pullF pullB meet nest (tri B F F) F (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B
  (Base6.trans meet nest pullF (carry _ _ B F (nest F F F (tri F F F) (tri F F F))) (Base6.n23 carry pullF pullB meet
  nest B F (tri F F (tri F F F)) (tri F F F) F))) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest eTBF (tri (tri F F (tri F F F)) (tri F F F) F)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri B F F) F T B (tri B B (tri (tri F F (tri F F F)) (tri F F F) F))))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest B (tri B B (tri (tri F F (tri F F F)) (tri F
  F F) F)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B))) (MetaClose.k3 carry
  pullF pullB meet nest (tri (tri B B F) F F) B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B (MetaClose.k1 carry pullF pullB meet nest (tri F F F)
  F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F)))) (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest B B (tri F (tri F F F) F) (tri F F F) F))) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest (tri F F F) F (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B F (tri F F F) F)) (carry _ _ B F (Base6.exch_of carry pullF pullB meet
  nest eBFT F)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri B (tri F F (tri F T F)) F) F F F
  F)) (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest F F (Base6.symm meet nest pullF (nest B F F (tri F T F) F))) (nest (tri B
  F F) (tri F T F) F F F)) (Base6.trans meet nest pullF (carry _ _ (tri B F F) F (Spine.Six.flip4FB carry pullF pullB
  meet nest eTFB F)) (Base6.symm meet nest pullF (nest (tri B F F) (tri F F F) F B F)))))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT (tri (tri B F F) (tri F F F)
  F)) (Base6.trans meet nest pullF (nest (tri (tri B F F) (tri F F F) F) F F F T) (MetaClose.k1 carry pullF pullB meet
  nest (tri F F F) T (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B F F) F F F F) (nest B
  F F F (tri F F F)))))) (Base6.trans meet nest pullF (nest B (tri F F F) (tri F F F) (tri F F F) T) (Base6.trans meet
  nest pullF (carry _ _ B T h) (Base6.n23 carry pullF pullB meet nest B (tri B T F) (tri B T F) (tri B T F)
  T)))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest (tri (tri B B F) F F) B B (tri B T F) (tri (tri B T F) (tri B T F)
  T))) (carry _ _ (tri (tri B B F) F F) (tri (tri B T F) (tri B T F) T) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT F)) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest F B B B F)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry
  pullF pullB meet nest eTBF F)))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri (tri B B
  F) F F) (tri F T B) B B (tri (tri B T F) (tri B T F) T)) (Base6.trans meet nest pullF (nest (tri B B F) F F (tri F T
  B) (tri B B (tri (tri B T F) (tri B T F) T))) (carry _ _ (tri B B F) (tri B B (tri (tri B T F) (tri B T F) T))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT B))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B F F F B))
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB B)))))))) (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri B B F) (tri (tri B T F) F F)
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri B T F)
  (tri B T F) T)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri B T F) T (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT F)) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F B B B F)) (Base6.symm meet nest
  pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF F))))) (nest (tri F T B) B B (tri B T F) T)))) (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B B F) (tri (tri B T F) F F) (tri F T B) (tri B B (tri B
  T F)) T))) (Base6.trans meet nest pullF (carry _ _ (tri B B F) T (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (nest (tri B T F) F F (tri F T B) (tri B B (tri B T F))) (carry _ _ (tri B T F) (tri B B (tri B T F))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT B))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B F F F B))
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB B)))))) (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest (tri B T F) (tri (tri B T F) F F) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT F)) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.glue_of carry pullF pullB meet nest F B B B F)) (Base6.symm meet nest pullF (Spine.Six.flip4FB
  carry pullF pullB meet nest eTBF F))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of
  carry pullF pullB meet nest (tri B T F) (tri (tri B T F) F F) (tri F T B) B B)) (MetaClose.k1 carry pullF pullB meet
  nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B T
  F) (tri B T F) F F (tri F T B)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri B T F)
  (tri B T F) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT
  B)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B F F F B))
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB B))))) (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri B T F) (tri B T F) (tri B T F) F F)))) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest F F (Base6.symm meet nest pullF h)) (Base6.trans meet nest pullF (nest
  (tri F F F) (tri F F F) (tri F F F) F F) (nest F F F (tri (tri F F F) (tri F F F) F) F))))))))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (nest (tri B B F) (tri F (tri F F (tri (tri F F F) (tri F F F) F)) F) B B T))
  (MetaClose.k1 carry pullF pullB meet nest B T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest B B F
  (tri F (tri F F (tri (tri F F F) (tri F F F) F)) F) B) (Base6.trans meet nest pullF (carry _ _ B B (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
  pullF pullB meet nest B F F (tri F F (tri (tri F F F) (tri F F F) F)) F)) (carry _ _ B F (Base6.trans meet nest
  pullF (MetaClose.k3 carry pullF pullB meet nest F F (MetaClose.k3 carry pullF pullB meet nest F F (Base6.glue_of
  carry pullF pullB meet nest F F F (tri F F F) F))) (Base6.trans meet nest pullF (ThmEN.lapF carry pullF pullB eTBF
  eFBT eBFT eTFB eBTF eFTB meet nest (tri F (tri F F F) F)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest B B B B (tri B B (tri F (tri F F F) F)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest B B (tri B B B) (tri B B (tri F (tri F F F) F)) F)) (Base6.symm meet nest pullF (nest (tri B B (tri B B B)) B
  B (tri F (tri F F F) F) F)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest (tri (tri B B (tri B B B)) B B) F (tri F F F) F F)) (MetaClose.k1 carry pullF pullB meet nest F F (Base6.symm
  meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri B B (tri B B B)) B B) F F F F)))) (Base6.trans
  meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB
  eBTF eFTB meet nest T) (tri (tri B B (tri B B B)) B B)) (nest (tri (tri (tri B B (tri B B B)) B B) B B) B B B B)))))
  (Base6.n23 carry pullF pullB meet nest B (tri (tri (tri B B (tri B B B)) B B) B B) (tri B B B) B B))) (Base6.trans
  meet nest pullF (carry _ _ B (tri (tri B B B) B B) (Base6.glue_of carry pullF pullB meet nest (tri B B (tri B B B))
  B B B B)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri B B (tri B B B)) B (tri B B B)
  (tri (tri B B B) B B)) (Base6.symm meet nest pullF (nest B B B (tri B B B) (tri B (tri B B B) (tri (tri B B B) B
  B))))))))))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B (tri (tri B B B) (tri B B B)
  (tri B (tri B B B) (tri (tri B B B) B B))) B T F) (Base6.symm meet nest pullF (nest B (tri B B B) (tri B B B) (tri B
  (tri B B B) (tri (tri B B B) B B)) (tri B T F)))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `BTT` in the three places -/
theorem p123_FFF_BTT (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri B T T) (tri B T T) (tri B T T))) :
    K (tri F F F) (tri B T T) :=
  pullB (tri B (tri B B B) (tri B B B)) (tri B (tri B B B) (tri B B B)) _ _ (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F F F) (tri B (tri B B B) (tri B B B)) B (tri B B B)
  (tri B B B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F
  F F) (tri (tri B (tri B B B) (tri B B B)) B (tri B B B)) B B B)) (carry _ _ (tri F F F) B (Base6.trans meet nest
  pullF (MetaClose.k1 carry pullF pullB meet nest B B (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest (tri B (tri B B B) (tri B B B)) B B B B))) (Base6.trans meet nest pullF (Spine.Six.flip6FB carry pullF
  pullB meet nest (ThmEN.lapF carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest T) (tri B (tri B B B) (tri B B
  B))) (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest
  (tri B (tri B B B) (tri B B B)) T T T T) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B
  (tri B B B) (tri B B B) (tri T T T) T) (Base6.n23 carry pullF pullB meet nest B B B B (tri (tri B B B) (tri T T T)
  T)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest B B
  (MetaClose.k3 carry pullF pullB meet nest B B (Base6.glue_of carry pullF pullB meet nest B B B (tri T T T) T)))
  (Base6.symm meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri B (tri T T T)
  T)))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F F F F (tri B (tri T T T) T)))) (Base6.symm meet nest pullF (Base6.glue_of
  carry pullF pullB meet nest F F F (tri F F F) (tri B (tri T T T) T)))))))))))) (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest (tri F F F) (tri (tri F F F) (tri F F F) (tri B (tri T T T) T)) T T B)
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri F F F) (tri F F F) (tri F F F) (tri B (tri T T
  T) T) (tri T T B))) (MetaClose.k1 carry pullF pullB meet nest (tri B (tri T T T) T) (tri T T B) h)))) (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (carry _ _ (tri (tri B T T) (tri B T T) (tri B T T)) (tri T T B)
  (Base6.symm meet nest pullF (nest B T T T T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri
  (tri B T T) (tri B T T) (tri B T T)) (tri B T T) T T (tri T T B))) (MetaClose.k1 carry pullF pullB meet nest T (tri
  T T B) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri B T T) (tri B T T) (tri B T T) (tri B T
  T) T) (Base6.trans meet nest pullF (carry _ _ (tri B T T) T (Base6.symm meet nest pullF h)) (Base6.symm meet nest
  pullF (nest (tri B T T) (tri F F F) (tri F F F) (tri F F F) T)))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (nest (tri (tri B T T) (tri F F F) (tri F F F)) F F F T)) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT (tri (tri B T T) (tri F F F) (tri F F F)))) (Base6.glue_of
  carry pullF pullB meet nest (tri (tri B T T) (tri F F F) (tri F F F)) B F F F))))))) (Base6.trans meet nest pullF
  (nest (tri (tri B T T) (tri F F F) (tri F F F)) B (tri F F F) T (tri T T B)) (Base6.trans meet nest pullF (nest (tri
  B T T) (tri F F F) (tri F F F) (tri B (tri F F F) T) (tri T T B)) (carry _ _ (tri B T T) (tri T T B) (Base6.trans
  meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F F F) F F F (tri B (tri F F F) T)) (Base6.trans meet
  nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F (tri F F (tri B (tri F F F) T))) (ThmEN.lapF carry
  pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri B (tri F F F) T))))))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B T T) B B
  (tri B B (tri B B (tri B (tri F F F) T))) (tri T T B)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
  meet nest (tri B T T) B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
  nest B B B (tri B B (tri B (tri F F F) T)) (tri T T B)) (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans
  meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B (tri F F F) T) (tri T T B)) (MetaClose.k3 carry
  pullF pullB meet nest B B (Base6.n23 carry pullF pullB meet nest B B (tri F F F) T (tri T T B)))))) (Base6.trans
  meet nest pullF (ThmEN.lapF carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest (tri (tri F F F) T (tri T T
  B))) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet
  nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T
  (nest F F F T (tri T T B))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F (tri F F T)
  (tri T T B)))) (Base6.trans meet nest pullF (carry _ _ T (tri T T B) (Base6.exch_of carry pullF pullB meet nest eTFB
  T)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F (tri F B T) (tri T T B)) (MetaClose.k3
  carry pullF pullB meet nest T F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
  pullB meet nest F (tri F B T) T T B)) (carry _ _ F B (Spine.Six.flip4FB carry pullF pullB meet nest eBTF F))))))))
  (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF (tri F (tri (tri F T T) T F) B))))))))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B T T) B T T (tri B T (tri T T (tri F (tri
  (tri F T T) T F) B))))))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri B T T) (tri B
  T T) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B T T T (tri F (tri (tri F T T) T F)
  B)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri B T
  T) (tri B T T) (tri B T T) T (tri F (tri (tri F T T) T F) B))) (MetaClose.k1 carry pullF pullB meet nest T (tri F
  (tri (tri F T T) T F) B) (Base6.symm meet nest pullF h))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.glue_of carry pullF pullB meet nest (tri F F F) (tri F F F) (tri F F F) T (tri F (tri (tri F T T) T F)
  B)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F F F) F F F (tri (tri F F F) T (tri F
  (tri (tri F T T) T F) B))) (Base6.glue_of carry pullF pullB meet nest F F F F (tri F F (tri (tri F F F) T (tri F
  (tri (tri F T T) T F) B)))))) (Base6.trans meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF
  eFTB meet nest (tri (tri F F F) T (tri F (tri (tri F T T) T F) B))) (Base6.trans meet nest pullF (MetaClose.k3 carry
  pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
  meet nest B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of
  carry pullF pullB meet nest B B (tri F F F) T (tri F (tri (tri F T T) T F) B))) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest T (tri F (tri (tri F T T) T F) B) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B F F F))
  (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF
  pullB meet nest B F F F T) (Base6.exch_of carry pullF pullB meet nest eBFT T)))) (Base6.glue_of carry pullF pullB
  meet nest F F (tri F T T) T (tri F (tri (tri F T T) T F) B)))) (Base6.trans meet nest pullF (MetaClose.k3 carry
  pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri F T T) T F (tri (tri F T T) T F) B)) (MetaClose.k1 carry pullF pullB
  meet nest (tri (tri F T T) T F) B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry
  pullF pullB meet nest eBTF F)) (nest F B T T T)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest
  (tri F (tri B T T) T) (tri F T T) T F B)) (MetaClose.k1 carry pullF pullB meet nest F B (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (nest (tri F (tri B T T) T) F T T T)) (MetaClose.k1 carry pullF pullB meet nest T T
  (Base6.trans meet nest pullF (nest F (tri B T T) T F T) (Base6.trans meet nest pullF (carry _ _ F T (Base6.symm meet
  nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBTF B))) (Base6.symm meet nest pullF (nest F (tri B B T)
  T T T)))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest
  F F (tri (tri (tri F (tri B B T) T) T T) T T) F B)) (MetaClose.k1 carry pullF pullB meet nest F B (Base6.trans meet
  nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of
  carry pullF pullB meet nest F F (tri (tri F (tri B B T) T) T T) T T)) (MetaClose.k1 carry pullF pullB meet nest T T
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F (tri
  B B T) T) T T)) (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
  pullB meet nest F F (Base6.symm meet nest pullF (nest F B B T T))) (Base6.symm meet nest pullF (Base6.glue_of carry
  pullF pullB meet nest F F (tri F B B) T T))))))) (Base6.trans meet nest pullF (Spine.Six.flip6FB carry pullF pullB
  meet nest (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest T) (tri F F (tri F B B)))
  (MetaClose.k1 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest
  F F (MetaClose.k1 carry pullF pullB meet nest F F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
  nest eTFB B)))) (Base6.trans meet nest pullF (nest (tri T F (tri F F B)) F F F F) (MetaClose.k1 carry pullF pullB
  meet nest (tri F F F) F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest T F F F B)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB T)))))))))
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri T T
  F) F F) (tri F F F) F F F) (MetaClose.k1 carry pullF pullB meet nest (tri F F F) (tri F F F) (Base6.glue_of carry
  pullF pullB meet nest T T F F F))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri
  F F F) (tri F F F) (tri F F F)) (MetaClose.k3 carry pullF pullB meet nest T T h))))))))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B (tri T T (tri (tri B T T) (tri B T T) (tri B T T))) F B))) (Base6.trans
  meet nest pullF (carry _ _ B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B T T (tri (tri B T T)
  (tri B T T) (tri B T T)) F)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri B T T) (tri B T T)
  (tri B T T) (tri B T T) F)) (MetaClose.k1 carry pullF pullB meet nest (tri B T T) F (Base6.symm meet nest pullF
  h))))) (Base6.n23 carry pullF pullB meet nest B (tri (tri F F F) (tri F F F) (tri F F F)) (tri B T T) F B))))
  (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri (tri F F F) (tri F F F) (tri F F F))
  (tri (tri B T T) F B)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (carry _ _ B (tri (tri B T T) F B) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B (tri F F F) (tri F F F) (tri F F
  F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri B B (tri F F F)) F F F (tri F F F)))
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri B B (tri F F F)) F F) F F F F))))
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF
  carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest T) (tri B B (tri F F F)))) (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (nest B B (tri F F F) T T) (Base6.trans
  meet nest pullF (carry _ _ B T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest B F F F T))
  (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT B)))) (Base6.symm meet nest pullF
  (nest B (tri B B F) F F T))))) (Spine.Six.flip4FB carry pullF pullB meet nest eFTB (tri B (tri B B F) F)))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T B (Base6.trans meet nest pullF (Base6.trans
  meet nest pullF (MetaClose.k1 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest B B B F F) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF F)))) (nest T
  B (tri B B F) T T)) (Base6.trans meet nest pullF (carry _ _ T T (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.n23 carry pullF pullB meet nest B B B F T) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
  meet nest eTBF T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet
  nest T B B B T)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT T))))) (Base6.symm
  meet nest pullF (nest T (tri T F B) B B T))))) (nest (tri T (tri T F B) B) B T T B)))) (Base6.glue_of carry pullF
  pullB meet nest (tri T (tri T F B) B) (tri B T T) B T T))))) (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (Base6.n23 carry pullF pullB meet nest B (tri (tri T (tri T F B) B) (tri B T T) (tri B T T)) (tri B T T) F B))
  (carry _ _ B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri T
  (tri T F B) B) (tri B T T) (tri B T T) (tri B T T) F) (Base6.trans meet nest pullF (carry _ _ (tri T (tri T F B) B)
  F (Base6.symm meet nest pullF h)) (Base6.symm meet nest pullF (nest (tri T (tri T F B) B) (tri F F F) (tri F F F)
  (tri F F F) F)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest (tri F F F) F (Base6.trans
  meet nest pullF (Base6.symm meet nest pullF (nest (tri T (tri T F B) B) F F F (tri F F F))) (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri (tri T (tri T F B) B) F F) F F F
  F)) (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet
  nest T) (tri T (tri T F B) B))))) (Base6.trans meet nest pullF (nest (tri (tri (tri T (tri T F B) B) B B) B B) B B
  (tri F F F) F) (carry _ _ (tri (tri (tri T (tri T F B) B) B B) B B) F (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B B F F F)) (Spine.Six.flip4FB
  carry pullF pullB meet nest eBFT B)) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest B F F F
  T) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT T) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F F F T T))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (nest (tri (tri T (tri T F B) B) B B) B B (tri F (tri F F T) T) F) (Base6.trans meet nest pullF (nest (tri T (tri T
  F B) B) B B (tri B B (tri F (tri F F T) T)) F) (MetaClose.k1 carry pullF pullB meet nest (tri B B (tri B B (tri F
  (tri F F T) T))) F (Base6.symm meet nest pullF (nest T T F B B))))) (Base6.trans meet nest pullF (Base6.trans meet
  nest pullF (nest (tri T T F) B B (tri B B (tri B B (tri F (tri F F T) T))) F) (carry _ _ (tri T T F) F (Base6.symm
  meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (tri F (tri F F T) T)))))
  (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T F (tri F F (tri F F (tri F F (tri F (tri
  F F T) T)))) F) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest F F F (tri F F (tri F F (tri F (tri F F T) T))) F)) (carry _ _ (tri F F F) F
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F (tri F
  (tri F F T) T))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest (tri F F F) F (Base6.n23
  carry pullF pullB meet nest F F F T T)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F F
  F) F F F (tri F T T))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest (tri F F F) (tri F F F)
  (tri F F F) (tri F T T) F)) (MetaClose.k1 carry pullF pullB meet nest (tri F T T) F h))))))))))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (nest B T T (tri (tri (tri B T T) (tri B T T) (tri B T T)) (tri F T T) F) B))
  (Base6.trans meet nest pullF (carry _ _ (tri B T T) B (Base6.glue_of carry pullF pullB meet nest (tri B T T) (tri B
  T T) (tri B T T) (tri F T T) F)) (Base6.symm meet nest pullF (nest (tri B T T) (tri B T T) (tri B T T) (tri (tri B T
  T) (tri F T T) F) B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB
  meet nest (tri (tri B T T) (tri F T T) F) B (Base6.symm meet nest pullF h)) (Base6.trans meet nest pullF (nest (tri
  F F F) (tri F F F) (tri F F F) (tri (tri B T T) (tri F T T) F) B) (carry _ _ (tri F F F) B (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri F F F) F
  F F (tri (tri B T T) (tri F T T) F)) (Base6.glue_of carry pullF pullB meet nest F F F F (tri F F (tri (tri B T T)
  (tri F T T) F)))) (Base6.trans meet nest pullF (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest
  (tri (tri B T T) (tri F T T) F)) (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest
  B B (Base6.trans meet nest pullF (nest B T T (tri F T T) F) (carry _ _ B F (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest T T F T T))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B
  (tri T (tri T F T) T) F)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri T
  (tri T F T) T)) F)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri T (tri T F T) T))) F)) (carry _ _ B F
  (Base6.trans meet nest pullF (ThmEN.lapF carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest (tri T (tri T F
  T) T)) (MetaClose.k3 carry pullF pullB meet nest T T (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri T F T) T)) (Base6.trans
  meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF T)))
  (Base6.symm meet nest pullF (nest T B T (tri T T T) T))))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF
  pullB meet nest B T T (tri T T (tri (tri T B T) (tri T T T) T)) F) (MetaClose.k3 carry pullF pullB meet nest B T
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest T T T (tri (tri T B T) (tri T T T) T) F))
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri T T T) (tri T B T) (tri T T T) T F)
  (MetaClose.k3 carry pullF pullB meet nest (tri T T T) (tri T B T) (Base6.symm meet nest pullF (Spine.Six.flip4FB
  carry pullF pullB meet nest eBTF T)))))))))))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet
  nest F F F (tri B T (tri (tri T T T) (tri T B T) (tri (tri T B T) T T))) B) (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest F F (Base6.n23 carry pullF pullB meet nest F B T (tri (tri T T T) (tri T B
  T) (tri (tri T B T) T T)) B)) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB (tri T
  (tri (tri T T T) (tri T B T) (tri (tri T B T) T T)) B))))))) (Base6.trans meet nest pullF (Base6.trans meet nest
  pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T F (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest F F T (tri (tri T T T) (tri T B T) (tri (tri T B T) T T)) B)) (carry _ _ F B (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest F T (Base6.glue_of carry pullF pullB meet nest T T T (tri T B T) (tri (tri
  T B T) T T))) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB (tri T (tri T B T) (tri
  (tri T B T) T T))) (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (MetaClose.k3 carry
  pullF pullB meet nest T B (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T (tri T B T) (nest
  T B T T T)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri T
  B T) T (tri B T T) T)) (carry _ _ T T (nest T B T T (tri B T T)))))) (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest T B T (tri T (tri B T T) (tri B T T)) T)) (carry _ _ T T
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest B T T (tri B T
  T) (tri B T T))) (Base6.symm meet nest pullF h)))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (nest F T T (tri T (tri (tri F F F) (tri F F F) (tri F F F)) T) B)) (Base6.n23 carry pullF pullB meet nest (tri F T
  T) T (tri (tri F F F) (tri F F F) (tri F F F)) T B))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (MetaClose.k3 carry pullF pullB meet nest (tri F T T) T (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri F F F) (tri F F F) (tri F F F) T B) (Base6.trans meet nest pullF
  (Base6.n23 carry pullF pullB meet nest (tri F F F) F F F (tri (tri F F F) T B)) (Base6.glue_of carry pullF pullB
  meet nest F F F F (tri F F (tri (tri F F F) T B))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
  (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri (tri F F F) T B))) (Base6.trans meet nest
  pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
  meet nest T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T (tri F F F) T B))) (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri T (tri F F F) T) B)))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest T T T (tri T T (tri T (tri F F F) T)) B)))))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest (tri F T T) T T (tri T T (tri T T (tri T (tri F F F) T))) B))) (Base6.trans
  meet nest pullF (nest F T T (tri T T (tri T T (tri T T (tri T (tri F F F) T)))) B) (Base6.trans meet nest pullF
  (carry _ _ F B (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (tri T T (tri T (tri F F F)
  T)))) (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri T T (tri T (tri F F F) T)))) B))))))
  (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB (tri F (tri F F (tri F F (tri T T (tri
  T (tri F F F) T)))) B)) (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.n23 carry pullF pullB meet nest F B F (tri F F (tri F F (tri T T (tri T (tri F F F) T)))) B))
  (carry _ _ F B (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT (tri F F (tri T T (tri T
  (tri F F F) T)))) (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans meet nest pullF (MetaClose.k3 carry
  pullF pullB meet nest F T (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest F F (Base6.trans
  meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest T T (Base6.trans meet nest
  pullF (Base6.symm meet nest pullF (nest T F F F T)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB
  meet nest eBFT T)))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T (tri T B F) F F)))
  (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F (Base6.symm meet nest pullF
  (Base6.exch_of carry pullF pullB meet nest eFTB F))) (nest F T (tri T T F) F F)))) (Base6.symm meet nest pullF
  (Base6.n23 carry pullF pullB meet nest F F F (tri T (tri T T F) F) F)))) (Base6.trans meet nest pullF (Base6.symm
  meet nest pullF (Base6.n23 carry pullF pullB meet nest F T F (tri F F (tri T (tri T T F) F)) F)) (carry _ _ F F
  (Base6.exch_of carry pullF pullB meet nest eTFB (tri T (tri T T F) F)))))))))))) (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F (tri F F (tri F (tri F F (tri F B (tri
  T (tri T T F) F))) F)) B)) (Base6.trans meet nest pullF (carry _ _ (tri F F F) B (Base6.trans meet nest pullF
  (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F (tri F F (tri F B (tri T (tri T T F)
  F))) F)) (carry _ _ (tri F F F) F (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F B
  (tri T (tri T T F) F)))))) (Base6.symm meet nest pullF (nest (tri F F F) (tri F F F) (tri (tri F F F) B (tri T (tri
  T T F) F)) F B))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
  nest F B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet
  nest pullF (Base6.glue_of carry pullF pullB meet nest (tri F F F) (tri F F F) (tri F F F) B (tri T (tri T T F) F)))
  (MetaClose.k1 carry pullF pullB meet nest B (tri T (tri T T F) F) h)) (Base6.trans meet nest pullF (MetaClose.k3
  carry pullF pullB meet nest (tri (tri B T T) (tri B T T) (tri B T T)) B (Base6.n23 carry pullF pullB meet nest T T T
  F F)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri (tri B T T) (tri B T T) (tri B T T)) B
  T T (tri T F F))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest (tri B T T) (tri B T T) (tri B T
  T) (tri B T T) (tri T F F)) (carry _ _ (tri B T T) (tri T F F) (Base6.symm meet nest pullF h))) (Base6.trans meet
  nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B T T) (tri (tri F F F) (tri F F
  F) (tri F F F)) T F F)) (carry _ _ (tri B T T) F (Base6.trans meet nest pullF (Base6.trans meet nest pullF
  (Base6.glue_of carry pullF pullB meet nest (tri F F F) (tri F F F) (tri F F F) T F) (Base6.n23 carry pullF pullB
  meet nest (tri F F F) F F F (tri (tri F F F) T F))) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest F F F F (tri F F (tri (tri F F F) T F))) (Base6.trans meet nest pullF (ThmEN.lapF carry pullF pullB eTBF
  eFBT eBFT eTFB eBTF eFTB meet nest (tri (tri F F F) T F)) (MetaClose.k3 carry pullF pullB meet nest B B
  (MetaClose.k3 carry pullF pullB meet nest B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
  carry pullF pullB meet nest B B (tri F F F) T F)) (carry _ _ B F (Base6.trans meet nest pullF (Base6.symm meet nest
  pullF (nest B F F F T)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT
  B))))))))))))))) (Base6.trans meet nest pullF (nest (tri B T T) (tri B B (tri B B (tri B (tri (tri B B F) F F) F)))
  F F B) (carry _ _ (tri B T T) B (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest F F
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
  meet nest B B B B (tri B (tri (tri B B F) F F) F))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB
  meet nest B (tri B B B) B (tri (tri B B F) F F) F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest
  (tri B (tri B B B) B) (tri B B F) F F F)) (MetaClose.k1 carry pullF pullB meet nest F F (Base6.symm meet nest pullF
  (nest (tri B (tri B B B) B) B B F F)))))) (Spine.Six.flip6FB carry pullF pullB meet nest (ThmEN.lapF carry pullF
  pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest T) (tri (tri B (tri B B B) B) B B)))))) (Base6.trans meet nest pullF
  (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B T T) (tri (tri (tri (tri B (tri B B B) B)
  B B) B B) B B) B B B) (carry _ _ (tri B T T) (tri B B B) (Base6.glue_of carry pullF pullB meet nest (tri (tri B (tri
  B B B) B) B B) B B B B))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest (tri B T T) (tri (tri
  B (tri B B B) B) B B) B (tri B B B) (tri B B B)) (carry _ _ (tri B T T) (tri B (tri B B B) (tri B B B))
  (Base6.glue_of carry pullF pullB meet nest B (tri B B B) B B B))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `T` on the two sides of `BBT` -/
theorem p13_FT_BBT (h : K (tri F (tri B B T) F) (tri T (tri B B T) T)) :
    K F T :=
  Base6.symm meet nest pullF (p13_FT_BBF (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `T` on the two sides of `BTT` -/
theorem p13_FT_BTT (h : K (tri F (tri B T T) F) (tri T (tri B T T) T)) :
    K F T :=
  Base6.symm meet nest pullF (p13_FT_BFF (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `T` on the two sides of `TFF` -/
theorem p13_FT_TFF (h : K (tri F (tri T F F) F) (tri T (tri T F F) T)) :
    K F T :=
  Base6.symm meet nest pullF (p13_FT_FTT (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `T` on the two sides of `TFT` -/
theorem p13_FT_TFT (h : K (tri F (tri T F T) F) (tri T (tri T F T) T)) :
    K F T :=
  Base6.symm meet nest pullF (p13_FT_FTF (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `T` on the two sides of `TBB` -/
theorem p13_FT_TBB (h : K (tri F (tri T B B) F) (tri T (tri T B B) T)) :
    K F T :=
  Base6.symm meet nest pullF (p13_FT_FBB (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `T` on the two sides of `TBT` -/
theorem p13_FT_TBT (h : K (tri F (tri T B T) F) (tri T (tri T B T) T)) :
    K F T :=
  Base6.symm meet nest pullF (p13_FT_FBF (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `T` on the two sides of `TTF` -/
theorem p13_FT_TTF (h : K (tri F (tri T T F) F) (tri T (tri T T F) T)) :
    K F T :=
  Base6.symm meet nest pullF (p13_FT_FFT (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `T` on the two sides of `TTB` -/
theorem p13_FT_TTB (h : K (tri F (tri T T B) F) (tri T (tri T T B) T)) :
    K F T :=
  Base6.symm meet nest pullF (p13_FT_FFB (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `T` on the two sides of `TTT` -/
theorem p13_FT_TTT (h : K (tri F (tri T T T) F) (tri T (tri T T T) T)) :
    K F T :=
  Base6.symm meet nest pullF (p13_FT_FFF (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `B` on the two sides of `FFF` -/
theorem p13_FB_FFF (h : K (tri F (tri F F F) F) (tri B (tri F F F) B)) :
    K F B :=
  p13_FT_FFF (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `B` on the two sides of `FFB` -/
theorem p13_FB_FFB (h : K (tri F (tri F F B) F) (tri B (tri F F B) B)) :
    K F B :=
  p13_FT_FFT (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `B` on the two sides of `FFT` -/
theorem p13_FB_FFT (h : K (tri F (tri F F T) F) (tri B (tri F F T) B)) :
    K F B :=
  p13_FT_FFB (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `B` on the two sides of `FBF` -/
theorem p13_FB_FBF (h : K (tri F (tri F B F) F) (tri B (tri F B F) B)) :
    K F B :=
  p13_FT_FTF (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `B` on the two sides of `FBB` -/
theorem p13_FB_FBB (h : K (tri F (tri F B B) F) (tri B (tri F B B) B)) :
    K F B :=
  p13_FT_FTT (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `B` on the two sides of `FTF` -/
theorem p13_FB_FTF (h : K (tri F (tri F T F) F) (tri B (tri F T F) B)) :
    K F B :=
  p13_FT_FBF (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `B` on the two sides of `FTT` -/
theorem p13_FB_FTT (h : K (tri F (tri F T T) F) (tri B (tri F T T) B)) :
    K F B :=
  p13_FT_FBB (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `B` on the two sides of `BFF` -/
theorem p13_FB_BFF (h : K (tri F (tri B F F) F) (tri B (tri B F F) B)) :
    K F B :=
  Base6.symm meet nest pullF (p13_FT_FTT (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `B` on the two sides of `BFB` -/
theorem p13_FB_BFB (h : K (tri F (tri B F B) F) (tri B (tri B F B) B)) :
    K F B :=
  Base6.symm meet nest pullF (p13_FT_FTF (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `B` on the two sides of `BBF` -/
theorem p13_FB_BBF (h : K (tri F (tri B B F) F) (tri B (tri B B F) B)) :
    K F B :=
  Base6.symm meet nest pullF (p13_FT_FFT (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `B` on the two sides of `BBB` -/
theorem p13_FB_BBB (h : K (tri F (tri B B B) F) (tri B (tri B B B) B)) :
    K F B :=
  Base6.symm meet nest pullF (p13_FT_FFF (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `B` on the two sides of `BBT` -/
theorem p13_FB_BBT (h : K (tri F (tri B B T) F) (tri B (tri B B T) B)) :
    K F B :=
  Base6.symm meet nest pullF (p13_FT_FFB (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `B` on the two sides of `BTB` -/
theorem p13_FB_BTB (h : K (tri F (tri B T B) F) (tri B (tri B T B) B)) :
    K F B :=
  Base6.symm meet nest pullF (p13_FT_FBF (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `B` on the two sides of `BTT` -/
theorem p13_FB_BTT (h : K (tri F (tri B T T) F) (tri B (tri B T T) B)) :
    K F B :=
  Base6.symm meet nest pullF (p13_FT_FBB (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `B` on the two sides of `TFF` -/
theorem p13_FB_TFF (h : K (tri F (tri T F F) F) (tri B (tri T F F) B)) :
    K F B :=
  p13_FT_BFF (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `B` on the two sides of `TBB` -/
theorem p13_FB_TBB (h : K (tri F (tri T B B) F) (tri B (tri T B B) B)) :
    K F B :=
  Base6.symm meet nest pullF (p13_FT_BFF (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `B` on the two sides of `TTF` -/
theorem p13_FB_TTF (h : K (tri F (tri T T F) F) (tri B (tri T T F) B)) :
    K F B :=
  p13_FT_BBF (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `B` on the two sides of `TTB` -/
theorem p13_FB_TTB (h : K (tri F (tri T T B) F) (tri B (tri T T B) B)) :
    K F B :=
  Base6.symm meet nest pullF (p13_FT_BBF (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `F` and `B` on the two sides of `TTT` -/
theorem p13_FB_TTT (h : K (tri F (tri T T T) F) (tri B (tri T T T) B)) :
    K F B :=
  p13_FT_BBB (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `B` and `T` on the two sides of `FFF` -/
theorem p13_BT_FFF (h : K (tri B (tri F F F) B) (tri T (tri F F F) T)) :
    K B T :=
  p13_FT_BBB (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `B` and `T` on the two sides of `FFB` -/
theorem p13_BT_FFB (h : K (tri B (tri F F B) B) (tri T (tri F F B) T)) :
    K B T :=
  p13_FT_BBF (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `B` and `T` on the two sides of `FFT` -/
theorem p13_BT_FFT (h : K (tri B (tri F F T) B) (tri T (tri F F T) T)) :
    K B T :=
  Base6.symm meet nest pullF (p13_FT_BBF (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `B` and `T` on the two sides of `FBB` -/
theorem p13_BT_FBB (h : K (tri B (tri F B B) B) (tri T (tri F B B) T)) :
    K B T :=
  p13_FT_BFF (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `B` and `T` on the two sides of `FTT` -/
theorem p13_BT_FTT (h : K (tri B (tri F T T) B) (tri T (tri F T T) T)) :
    K B T :=
  Base6.symm meet nest pullF (p13_FT_BFF (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `B` and `T` on the two sides of `BFF` -/
theorem p13_BT_BFF (h : K (tri B (tri B F F) B) (tri T (tri B F F) T)) :
    K B T :=
  p13_FT_FBB (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `B` and `T` on the two sides of `BFB` -/
theorem p13_BT_BFB (h : K (tri B (tri B F B) B) (tri T (tri B F B) T)) :
    K B T :=
  p13_FT_FBF (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `B` and `T` on the two sides of `BBF` -/
theorem p13_BT_BBF (h : K (tri B (tri B B F) B) (tri T (tri B B F) T)) :
    K B T :=
  p13_FT_FFB (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `B` and `T` on the two sides of `BBB` -/
theorem p13_BT_BBB (h : K (tri B (tri B B B) B) (tri T (tri B B B) T)) :
    K B T :=
  p13_FT_FFF (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `B` and `T` on the two sides of `BBT` -/
theorem p13_BT_BBT (h : K (tri B (tri B B T) B) (tri T (tri B B T) T)) :
    K B T :=
  p13_FT_FFT (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `B` and `T` on the two sides of `BTB` -/
theorem p13_BT_BTB (h : K (tri B (tri B T B) B) (tri T (tri B T B) T)) :
    K B T :=
  p13_FT_FTF (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `B` and `T` on the two sides of `BTT` -/
theorem p13_BT_BTT (h : K (tri B (tri B T T) B) (tri T (tri B T T) T)) :
    K B T :=
  p13_FT_FTT (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `B` and `T` on the two sides of `TFF` -/
theorem p13_BT_TFF (h : K (tri B (tri T F F) B) (tri T (tri T F F) T)) :
    K B T :=
  Base6.symm meet nest pullF (p13_FT_FBB (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `B` and `T` on the two sides of `TFT` -/
theorem p13_BT_TFT (h : K (tri B (tri T F T) B) (tri T (tri T F T) T)) :
    K B T :=
  Base6.symm meet nest pullF (p13_FT_FBF (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `B` and `T` on the two sides of `TBB` -/
theorem p13_BT_TBB (h : K (tri B (tri T B B) B) (tri T (tri T B B) T)) :
    K B T :=
  Base6.symm meet nest pullF (p13_FT_FTT (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `B` and `T` on the two sides of `TBT` -/
theorem p13_BT_TBT (h : K (tri B (tri T B T) B) (tri T (tri T B T) T)) :
    K B T :=
  Base6.symm meet nest pullF (p13_FT_FTF (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `B` and `T` on the two sides of `TTF` -/
theorem p13_BT_TTF (h : K (tri B (tri T T F) B) (tri T (tri T T F) T)) :
    K B T :=
  Base6.symm meet nest pullF (p13_FT_FFB (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `B` and `T` on the two sides of `TTB` -/
theorem p13_BT_TTB (h : K (tri B (tri T T B) B) (tri T (tri T T B) T)) :
    K B T :=
  Base6.symm meet nest pullF (p13_FT_FFT (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `B` and `T` on the two sides of `TTT` -/
theorem p13_BT_TTT (h : K (tri B (tri T T T) B) (tri T (tri T T T) T)) :
    K B T :=
  Base6.symm meet nest pullF (p13_FT_FFF (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `FFT` in the three places -/
theorem p123_FFF_FFT (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri F F T) (tri F F T) (tri F F T))) :
    K (tri F F F) (tri F F T) :=
  p123_FFF_FFB (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `FTF` in the three places -/
theorem p123_FFF_FTF (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri F T F) (tri F T F) (tri F T F))) :
    K (tri F F F) (tri F T F) :=
  p123_FFF_FBF (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `FTB` in the three places -/
theorem p123_FFF_FTB (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri F T B) (tri F T B) (tri F T B))) :
    K (tri F F F) (tri F T B) :=
  p123_FFF_FBT (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `FTT` in the three places -/
theorem p123_FFF_FTT (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri F T T) (tri F T T) (tri F T T))) :
    K (tri F F F) (tri F T T) :=
  p123_FFF_FBB (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `TFF` in the three places -/
theorem p123_FFF_TFF (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri T F F) (tri T F F) (tri T F F))) :
    K (tri F F F) (tri T F F) :=
  p123_FFF_BFF (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `TFB` in the three places -/
theorem p123_FFF_TFB (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri T F B) (tri T F B) (tri T F B))) :
    K (tri F F F) (tri T F B) :=
  p123_FFF_BFT (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `TBF` in the three places -/
theorem p123_FFF_TBF (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri T B F) (tri T B F) (tri T B F))) :
    K (tri F F F) (tri T B F) :=
  p123_FFF_BTF (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `TBB` in the three places -/
theorem p123_FFF_TBB (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri T B B) (tri T B B) (tri T B B))) :
    K (tri F F F) (tri T B B) :=
  p123_FFF_BTT (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `TTF` in the three places -/
theorem p123_FFF_TTF (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri T T F) (tri T T F) (tri T T F))) :
    K (tri F F F) (tri T T F) :=
  p123_FFF_BBF (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `TTB` in the three places -/
theorem p123_FFF_TTB (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri T T B) (tri T T B) (tri T T B))) :
    K (tri F F F) (tri T T B) :=
  p123_FFF_BBT (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFF` and `TTT` in the three places -/
theorem p123_FFF_TTT (h : K (tri (tri F F F) (tri F F F) (tri F F F)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri F F F) (tri T T T) :=
  p123_FFF_BBB (F := F) (B := T) (T := B) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFB` and `BBB` in the three places -/
theorem p123_FFB_BBB (h : K (tri (tri F F B) (tri F F B) (tri F F B)) (tri (tri B B B) (tri B B B) (tri B B B))) :
    K (tri F F B) (tri B B B) :=
  Base6.symm meet nest pullF (p123_FFF_BBF (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFB` and `TTT` in the three places -/
theorem p123_FFB_TTT (h : K (tri (tri F F B) (tri F F B) (tri F F B)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri F F B) (tri T T T) :=
  Base6.symm meet nest pullF (p123_FFF_BBT (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFT` and `BBB` in the three places -/
theorem p123_FFT_BBB (h : K (tri (tri F F T) (tri F F T) (tri F F T)) (tri (tri B B B) (tri B B B) (tri B B B))) :
    K (tri F F T) (tri B B B) :=
  Base6.symm meet nest pullF (p123_FFF_BBT (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FFT` and `TTT` in the three places -/
theorem p123_FFT_TTT (h : K (tri (tri F F T) (tri F F T) (tri F F T)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri F F T) (tri T T T) :=
  Base6.symm meet nest pullF (p123_FFF_BBF (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FBB` and `BBB` in the three places -/
theorem p123_FBB_BBB (h : K (tri (tri F B B) (tri F B B) (tri F B B)) (tri (tri B B B) (tri B B B) (tri B B B))) :
    K (tri F B B) (tri B B B) :=
  Base6.symm meet nest pullF (p123_FFF_BFF (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FBB` and `TTT` in the three places -/
theorem p123_FBB_TTT (h : K (tri (tri F B B) (tri F B B) (tri F B B)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri F B B) (tri T T T) :=
  Base6.symm meet nest pullF (p123_FFF_BTT (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FBT` and `BBB` in the three places -/
theorem p123_FBT_BBB (h : K (tri (tri F B T) (tri F B T) (tri F B T)) (tri (tri B B B) (tri B B B) (tri B B B))) :
    K (tri F B T) (tri B B B) :=
  Base6.symm meet nest pullF (p123_FFF_BFT (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FBT` and `TTT` in the three places -/
theorem p123_FBT_TTT (h : K (tri (tri F B T) (tri F B T) (tri F B T)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri F B T) (tri T T T) :=
  Base6.symm meet nest pullF (p123_FFF_BTF (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FTB` and `BBB` in the three places -/
theorem p123_FTB_BBB (h : K (tri (tri F T B) (tri F T B) (tri F T B)) (tri (tri B B B) (tri B B B) (tri B B B))) :
    K (tri F T B) (tri B B B) :=
  Base6.symm meet nest pullF (p123_FFF_BTF (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FTB` and `TTT` in the three places -/
theorem p123_FTB_TTT (h : K (tri (tri F T B) (tri F T B) (tri F T B)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri F T B) (tri T T T) :=
  Base6.symm meet nest pullF (p123_FFF_BFT (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FTT` and `BBB` in the three places -/
theorem p123_FTT_BBB (h : K (tri (tri F T T) (tri F T T) (tri F T T)) (tri (tri B B B) (tri B B B) (tri B B B))) :
    K (tri F T T) (tri B B B) :=
  Base6.symm meet nest pullF (p123_FFF_BTT (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `FTT` and `TTT` in the three places -/
theorem p123_FTT_TTT (h : K (tri (tri F T T) (tri F T T) (tri F T T)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri F T T) (tri T T T) :=
  Base6.symm meet nest pullF (p123_FFF_BFF (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BFF` and `BBB` in the three places -/
theorem p123_BFF_BBB (h : K (tri (tri B F F) (tri B F F) (tri B F F)) (tri (tri B B B) (tri B B B) (tri B B B))) :
    K (tri B F F) (tri B B B) :=
  Base6.symm meet nest pullF (p123_FFF_FBB (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BFF` and `TTT` in the three places -/
theorem p123_BFF_TTT (h : K (tri (tri B F F) (tri B F F) (tri B F F)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri B F F) (tri T T T) :=
  Base6.symm meet nest pullF (p123_FFF_BTT (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BFB` and `BBB` in the three places -/
theorem p123_BFB_BBB (h : K (tri (tri B F B) (tri B F B) (tri B F B)) (tri (tri B B B) (tri B B B) (tri B B B))) :
    K (tri B F B) (tri B B B) :=
  Base6.symm meet nest pullF (p123_FFF_FBF (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BFT` and `BBB` in the three places -/
theorem p123_BFT_BBB (h : K (tri (tri B F T) (tri B F T) (tri B F T)) (tri (tri B B B) (tri B B B) (tri B B B))) :
    K (tri B F T) (tri B B B) :=
  Base6.symm meet nest pullF (p123_FFF_FBT (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BFT` and `TTT` in the three places -/
theorem p123_BFT_TTT (h : K (tri (tri B F T) (tri B F T) (tri B F T)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri B F T) (tri T T T) :=
  Base6.symm meet nest pullF (p123_FFF_BTF (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BBF` and `BBB` in the three places -/
theorem p123_BBF_BBB (h : K (tri (tri B B F) (tri B B F) (tri B B F)) (tri (tri B B B) (tri B B B) (tri B B B))) :
    K (tri B B F) (tri B B B) :=
  Base6.symm meet nest pullF (p123_FFF_FFB (F := B) (B := F) (T := T) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BBF` and `TTT` in the three places -/
theorem p123_BBF_TTT (h : K (tri (tri B B F) (tri B B F) (tri B B F)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri B B F) (tri T T T) :=
  Base6.symm meet nest pullF (p123_FFF_BBT (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BBB` and `BBT` in the three places -/
theorem p123_BBB_BBT (h : K (tri (tri B B B) (tri B B B) (tri B B B)) (tri (tri B B T) (tri B B T) (tri B B T))) :
    K (tri B B B) (tri B B T) :=
  p123_FFF_FFB (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BBB` and `BTF` in the three places -/
theorem p123_BBB_BTF (h : K (tri (tri B B B) (tri B B B) (tri B B B)) (tri (tri B T F) (tri B T F) (tri B T F))) :
    K (tri B B B) (tri B T F) :=
  p123_FFF_FBT (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BBB` and `BTB` in the three places -/
theorem p123_BBB_BTB (h : K (tri (tri B B B) (tri B B B) (tri B B B)) (tri (tri B T B) (tri B T B) (tri B T B))) :
    K (tri B B B) (tri B T B) :=
  p123_FFF_FBF (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BBB` and `BTT` in the three places -/
theorem p123_BBB_BTT (h : K (tri (tri B B B) (tri B B B) (tri B B B)) (tri (tri B T T) (tri B T T) (tri B T T))) :
    K (tri B B B) (tri B T T) :=
  p123_FFF_FBB (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BBB` and `TFF` in the three places -/
theorem p123_BBB_TFF (h : K (tri (tri B B B) (tri B B B) (tri B B B)) (tri (tri T F F) (tri T F F) (tri T F F))) :
    K (tri B B B) (tri T F F) :=
  p123_FFF_BTT (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BBB` and `TFB` in the three places -/
theorem p123_BBB_TFB (h : K (tri (tri B B B) (tri B B B) (tri B B B)) (tri (tri T F B) (tri T F B) (tri T F B))) :
    K (tri B B B) (tri T F B) :=
  p123_FFF_BTF (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BBB` and `TBF` in the three places -/
theorem p123_BBB_TBF (h : K (tri (tri B B B) (tri B B B) (tri B B B)) (tri (tri T B F) (tri T B F) (tri T B F))) :
    K (tri B B B) (tri T B F) :=
  p123_FFF_BFT (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BBB` and `TBB` in the three places -/
theorem p123_BBB_TBB (h : K (tri (tri B B B) (tri B B B) (tri B B B)) (tri (tri T B B) (tri T B B) (tri T B B))) :
    K (tri B B B) (tri T B B) :=
  p123_FFF_BFF (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BBB` and `TTF` in the three places -/
theorem p123_BBB_TTF (h : K (tri (tri B B B) (tri B B B) (tri B B B)) (tri (tri T T F) (tri T T F) (tri T T F))) :
    K (tri B B B) (tri T T F) :=
  p123_FFF_BBT (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BBB` and `TTB` in the three places -/
theorem p123_BBB_TTB (h : K (tri (tri B B B) (tri B B B) (tri B B B)) (tri (tri T T B) (tri T T B) (tri T T B))) :
    K (tri B B B) (tri T T B) :=
  p123_FFF_BBF (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BBB` and `TTT` in the three places -/
theorem p123_BBB_TTT (h : K (tri (tri B B B) (tri B B B) (tri B B B)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri B B B) (tri T T T) :=
  p123_FFF_BBB (F := B) (B := T) (T := F) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest h

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BBT` and `TTT` in the three places -/
theorem p123_BBT_TTT (h : K (tri (tri B B T) (tri B B T) (tri B B T)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri B B T) (tri T T T) :=
  Base6.symm meet nest pullF (p123_FFF_BBF (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BTF` and `TTT` in the three places -/
theorem p123_BTF_TTT (h : K (tri (tri B T F) (tri B T F) (tri B T F)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri B T F) (tri T T T) :=
  Base6.symm meet nest pullF (p123_FFF_BFT (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `BTT` and `TTT` in the three places -/
theorem p123_BTT_TTT (h : K (tri (tri B T T) (tri B T T) (tri B T T)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri B T T) (tri T T T) :=
  Base6.symm meet nest pullF (p123_FFF_BFF (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TFF` and `TTT` in the three places -/
theorem p123_TFF_TTT (h : K (tri (tri T F F) (tri T F F) (tri T F F)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri T F F) (tri T T T) :=
  Base6.symm meet nest pullF (p123_FFF_FBB (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TFB` and `TTT` in the three places -/
theorem p123_TFB_TTT (h : K (tri (tri T F B) (tri T F B) (tri T F B)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri T F B) (tri T T T) :=
  Base6.symm meet nest pullF (p123_FFF_FBT (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TFT` and `TTT` in the three places -/
theorem p123_TFT_TTT (h : K (tri (tri T F T) (tri T F T) (tri T F T)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri T F T) (tri T T T) :=
  Base6.symm meet nest pullF (p123_FFF_FBF (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TBF` and `TTT` in the three places -/
theorem p123_TBF_TTT (h : K (tri (tri T B F) (tri T B F) (tri T B F)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri T B F) (tri T T T) :=
  Base6.symm meet nest pullF (p123_FFF_FBT (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TBB` and `TTT` in the three places -/
theorem p123_TBB_TTT (h : K (tri (tri T B B) (tri T B B) (tri T B B)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri T B B) (tri T T T) :=
  Base6.symm meet nest pullF (p123_FFF_FBB (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TBT` and `TTT` in the three places -/
theorem p123_TBT_TTT (h : K (tri (tri T B T) (tri T B T) (tri T B T)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri T B T) (tri T T T) :=
  Base6.symm meet nest pullF (p123_FFF_FBF (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TTF` and `TTT` in the three places -/
theorem p123_TTF_TTT (h : K (tri (tri T T F) (tri T T F) (tri T T F)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri T T F) (tri T T T) :=
  Base6.symm meet nest pullF (p123_FFF_FFB (F := T) (B := F) (T := B) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB
  meet nest (Base6.symm meet nest pullF h))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `TTB` and `TTT` in the three places -/
theorem p123_TTB_TTT (h : K (tri (tri T T B) (tri T T B) (tri T T B)) (tri (tri T T T) (tri T T T) (tri T T T))) :
    K (tri T T B) (tri T T T) :=
  Base6.symm meet nest pullF (p123_FFF_FFB (F := T) (B := B) (T := F) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF
  meet nest (Base6.symm meet nest pullF h))

end Lines
end PlaceRules
end Tristar3

#print axioms Tristar3.PlaceRules.p13_FT_FFF
#print axioms Tristar3.PlaceRules.p13_FT_FFB
#print axioms Tristar3.PlaceRules.p13_FT_FFT
#print axioms Tristar3.PlaceRules.p13_FT_FBF
#print axioms Tristar3.PlaceRules.p13_FT_FBB
#print axioms Tristar3.PlaceRules.p13_FT_FTF
#print axioms Tristar3.PlaceRules.p13_FT_FTT
#print axioms Tristar3.PlaceRules.p13_FT_BFF
#print axioms Tristar3.PlaceRules.p13_FT_BBF
#print axioms Tristar3.PlaceRules.p13_FT_BBB
#print axioms Tristar3.PlaceRules.p123_FFF_FFB
#print axioms Tristar3.PlaceRules.p123_FFF_FBF
#print axioms Tristar3.PlaceRules.p123_FFF_FBB
#print axioms Tristar3.PlaceRules.p123_FFF_FBT
#print axioms Tristar3.PlaceRules.p123_FFF_BFF
#print axioms Tristar3.PlaceRules.p123_FFF_BFT
#print axioms Tristar3.PlaceRules.p123_FFF_BBF
#print axioms Tristar3.PlaceRules.p123_FFF_BBB
#print axioms Tristar3.PlaceRules.p123_FFF_BBT
#print axioms Tristar3.PlaceRules.p123_FFF_BTF
#print axioms Tristar3.PlaceRules.p123_FFF_BTT
#print axioms Tristar3.PlaceRules.p13_FT_BBT
#print axioms Tristar3.PlaceRules.p13_FT_BTT
#print axioms Tristar3.PlaceRules.p13_FT_TFF
#print axioms Tristar3.PlaceRules.p13_FT_TFT
#print axioms Tristar3.PlaceRules.p13_FT_TBB
#print axioms Tristar3.PlaceRules.p13_FT_TBT
#print axioms Tristar3.PlaceRules.p13_FT_TTF
#print axioms Tristar3.PlaceRules.p13_FT_TTB
#print axioms Tristar3.PlaceRules.p13_FT_TTT
#print axioms Tristar3.PlaceRules.p13_FB_FFF
#print axioms Tristar3.PlaceRules.p13_FB_FFB
#print axioms Tristar3.PlaceRules.p13_FB_FFT
#print axioms Tristar3.PlaceRules.p13_FB_FBF
#print axioms Tristar3.PlaceRules.p13_FB_FBB
#print axioms Tristar3.PlaceRules.p13_FB_FTF
#print axioms Tristar3.PlaceRules.p13_FB_FTT
#print axioms Tristar3.PlaceRules.p13_FB_BFF
#print axioms Tristar3.PlaceRules.p13_FB_BFB
#print axioms Tristar3.PlaceRules.p13_FB_BBF
#print axioms Tristar3.PlaceRules.p13_FB_BBB
#print axioms Tristar3.PlaceRules.p13_FB_BBT
#print axioms Tristar3.PlaceRules.p13_FB_BTB
#print axioms Tristar3.PlaceRules.p13_FB_BTT
#print axioms Tristar3.PlaceRules.p13_FB_TFF
#print axioms Tristar3.PlaceRules.p13_FB_TBB
#print axioms Tristar3.PlaceRules.p13_FB_TTF
#print axioms Tristar3.PlaceRules.p13_FB_TTB
#print axioms Tristar3.PlaceRules.p13_FB_TTT
#print axioms Tristar3.PlaceRules.p13_BT_FFF
#print axioms Tristar3.PlaceRules.p13_BT_FFB
#print axioms Tristar3.PlaceRules.p13_BT_FFT
#print axioms Tristar3.PlaceRules.p13_BT_FBB
#print axioms Tristar3.PlaceRules.p13_BT_FTT
#print axioms Tristar3.PlaceRules.p13_BT_BFF
#print axioms Tristar3.PlaceRules.p13_BT_BFB
#print axioms Tristar3.PlaceRules.p13_BT_BBF
#print axioms Tristar3.PlaceRules.p13_BT_BBB
#print axioms Tristar3.PlaceRules.p13_BT_BBT
#print axioms Tristar3.PlaceRules.p13_BT_BTB
#print axioms Tristar3.PlaceRules.p13_BT_BTT
#print axioms Tristar3.PlaceRules.p13_BT_TFF
#print axioms Tristar3.PlaceRules.p13_BT_TFT
#print axioms Tristar3.PlaceRules.p13_BT_TBB
#print axioms Tristar3.PlaceRules.p13_BT_TBT
#print axioms Tristar3.PlaceRules.p13_BT_TTF
#print axioms Tristar3.PlaceRules.p13_BT_TTB
#print axioms Tristar3.PlaceRules.p13_BT_TTT
#print axioms Tristar3.PlaceRules.p123_FFF_FFT
#print axioms Tristar3.PlaceRules.p123_FFF_FTF
#print axioms Tristar3.PlaceRules.p123_FFF_FTB
#print axioms Tristar3.PlaceRules.p123_FFF_FTT
#print axioms Tristar3.PlaceRules.p123_FFF_TFF
#print axioms Tristar3.PlaceRules.p123_FFF_TFB
#print axioms Tristar3.PlaceRules.p123_FFF_TBF
#print axioms Tristar3.PlaceRules.p123_FFF_TBB
#print axioms Tristar3.PlaceRules.p123_FFF_TTF
#print axioms Tristar3.PlaceRules.p123_FFF_TTB
#print axioms Tristar3.PlaceRules.p123_FFF_TTT
#print axioms Tristar3.PlaceRules.p123_FFB_BBB
#print axioms Tristar3.PlaceRules.p123_FFB_TTT
#print axioms Tristar3.PlaceRules.p123_FFT_BBB
#print axioms Tristar3.PlaceRules.p123_FFT_TTT
#print axioms Tristar3.PlaceRules.p123_FBB_BBB
#print axioms Tristar3.PlaceRules.p123_FBB_TTT
#print axioms Tristar3.PlaceRules.p123_FBT_BBB
#print axioms Tristar3.PlaceRules.p123_FBT_TTT
#print axioms Tristar3.PlaceRules.p123_FTB_BBB
#print axioms Tristar3.PlaceRules.p123_FTB_TTT
#print axioms Tristar3.PlaceRules.p123_FTT_BBB
#print axioms Tristar3.PlaceRules.p123_FTT_TTT
#print axioms Tristar3.PlaceRules.p123_BFF_BBB
#print axioms Tristar3.PlaceRules.p123_BFF_TTT
#print axioms Tristar3.PlaceRules.p123_BFB_BBB
#print axioms Tristar3.PlaceRules.p123_BFT_BBB
#print axioms Tristar3.PlaceRules.p123_BFT_TTT
#print axioms Tristar3.PlaceRules.p123_BBF_BBB
#print axioms Tristar3.PlaceRules.p123_BBF_TTT
#print axioms Tristar3.PlaceRules.p123_BBB_BBT
#print axioms Tristar3.PlaceRules.p123_BBB_BTF
#print axioms Tristar3.PlaceRules.p123_BBB_BTB
#print axioms Tristar3.PlaceRules.p123_BBB_BTT
#print axioms Tristar3.PlaceRules.p123_BBB_TFF
#print axioms Tristar3.PlaceRules.p123_BBB_TFB
#print axioms Tristar3.PlaceRules.p123_BBB_TBF
#print axioms Tristar3.PlaceRules.p123_BBB_TBB
#print axioms Tristar3.PlaceRules.p123_BBB_TTF
#print axioms Tristar3.PlaceRules.p123_BBB_TTB
#print axioms Tristar3.PlaceRules.p123_BBB_TTT
#print axioms Tristar3.PlaceRules.p123_BBT_TTT
#print axioms Tristar3.PlaceRules.p123_BTF_TTT
#print axioms Tristar3.PlaceRules.p123_BTT_TTT
#print axioms Tristar3.PlaceRules.p123_TFF_TTT
#print axioms Tristar3.PlaceRules.p123_TFB_TTT
#print axioms Tristar3.PlaceRules.p123_TFT_TTT
#print axioms Tristar3.PlaceRules.p123_TBF_TTT
#print axioms Tristar3.PlaceRules.p123_TBB_TTT
#print axioms Tristar3.PlaceRules.p123_TBT_TTT
#print axioms Tristar3.PlaceRules.p123_TTF_TTT
#print axioms Tristar3.PlaceRules.p123_TTB_TTT
