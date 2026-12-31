module

prelude
public import Base6
public import SpineSix
public import SpineTurns
public import MetaClose
public import CollapseForms

/-! The two stages of the collapse at `xyxyz ~ zyzyx` and at its reverse, `xyzyz ~ zyxyx`. The words are in the letters
`T`, `F`, `B`, the `x`, `y`, `z` of the comments; the names end in `c2` at the first pair and in `c6` at its reverse.
For each pair there are two written words `U` and `W` of fifteen letters.

- The first stage (`stage1_c2`, `stage1_c6`): over the eleven lines, the tie of the pair gives `[U y U] ~ [W y W]`.
- The second stage (`letters_c2`, `letters_c6`): the tie of the pair and `U ~ W` tie the letters `x` and `y`.

The second stage has `U ~ W` as a premise: nothing here takes `[U y U] ~ [W y W]` to `U ~ W`, so the two stages together
are no derivation of a tie of two letters from the tie of the pair alone.

Each proof is a chain. A step is one nesting, one exchange (in front of a word by `Base6.exch_of`, behind a word by
`Spine.Six.flip4FB`), one lap `a^6 ~ b^6` (`Spine.Centre.lapF` and `lapB`, behind a word by `Spine.Six.flip6FB`), or
one tie that is a premise or proved just before, at one place of the word; `carry`, `MetaClose.k1` and `MetaClose.k3`
carry it to its place. The words of a step written `_` are those of the word it acts on. A tie proved in a context is
freed from it by the cancellations. The premise is read with two letters exchanged too, since the cube of the third
letter carries it there (`Spine.Six.catalyst`). The second stage goes by ties of nine letters and fewer, each written
with its strings, to a tie of two words of three letters, whose collapse form is in `CollapseForms`. -/

@[expose] public section

namespace Tristar3
namespace Collapse5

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
/-- `zyzyx ~ xyxyz` gives `[U y U] ~ [W y W]`, `U = x^6 y y z z x x z z x`, `W = x z z x x z z x z z x x z z z`: the
premise is used twice, once as it stands and once with `x` and `y` exchanged -/
theorem stage1_c2 (h : K (tri B F (tri B F T)) (tri T F (tri T F B))) :
    K (tri (tri T T (tri T T (tri T T (tri F F (tri B B (tri T T (tri B B T)))))))
        F (tri T T (tri T T (tri T T (tri F F (tri B B (tri T T (tri B B T))))))))
      (tri (tri T B (tri B T (tri T B (tri B T (tri B B (tri T T (tri B B B)))))))
        F (tri T B (tri B T (tri T B (tri B T (tri B B (tri T T (tri B B B)))))))) :=
  -- the premise with `x` and `y` exchanged, by the cube of `z`: `zxzxy ~ yxyxz`
  have hz : K (tri B T (tri B T F)) (tri F T (tri F T B)) :=
    (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet
      nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eTBF) (Spine.Six.conj_tri carry pullF pullB meet
      nest (Base6.refl meet nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest
      pullF eFBT) B) B) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eFBT) (Base6.symm
      meet nest pullF eTBF) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eFBT)
      (Base6.symm meet nest pullF eTBF) (Base6.refl meet nest pullF (tri B B (tri B B B))) B) B) h)
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (MetaClose.k3 carry pullF pullB meet
    nest _ _ (MetaClose.k3 carry pullF pullB meet nest _ _ (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.symm
    meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))) (Base6.symm meet nest pullF (Base6.n23
    carry pullF pullB meet nest _ _ _ _ _)))) (MetaClose.k1 carry pullF pullB meet nest _ _ (MetaClose.k3 carry pullF
    pullB meet nest _ _ (MetaClose.k3 carry pullF pullB meet nest _ _ (MetaClose.k3 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
    carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _)))) (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (carry _ _ _ _ (Base6.symm
    meet nest pullF (nest _ _ _ _ _)))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _
    _)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _
    _)) (nest _ _ _ _ _))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
    nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (nest _ _ _ _ _)
    (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB
    meet nest _ _ (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet nest pullF (Base6.n23 carry pullF
    pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (nest _ _ _
    _ _) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF
    pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.exch_of carry
    pullF pullB meet nest eFTB _)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)
    (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest
    _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.exch_of carry pullF
    pullB meet nest eBTF _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm
    meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _
    _)))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Centre.lapB carry pullF pullB meet
    nest eFTB eBFT eFBT _)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans
    meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (carry _ _ _ _ (Base6.symm meet nest pullF (nest _ _ _ _
    _))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))) (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))))))))))) (Base6.trans meet nest pullF (Base6.symm
    meet nest pullF (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _)) (MetaClose.k3 carry pullF pullB
    meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
    meet nest _ _ _ _ _))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _
    _ _ _ _))) (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eTBF _)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
    meet nest _ _ (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.symm meet
    nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))) (Base6.symm meet nest pullF (nest _ _ _ _ _))))
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)
    (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _
    _ _ _ _)))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest
    pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eTBF _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))))) (Base6.trans
    meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet
    nest pullF (nest _ _ _ _ _))))) (nest _ _ _ _ _))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT _)) (Base6.symm meet
    nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (nest _ _ _ _ _)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT _)))))
    (Base6.symm meet nest pullF (nest _ _ _ _ _))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
    nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF
    pullB meet nest _ _ (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet nest pullF (Base6.n23 carry
    pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (nest
    _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))) (Base6.symm meet nest pullF (Base6.n23 carry
    pullF pullB meet nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ _ _
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT
    eFBT _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
    meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _
    _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
    meet nest _ _ _ _ _))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
    meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))))) (Base6.n23 carry pullF pullB meet nest _ _
    _ _ _)) (Base6.trans meet nest pullF (nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ _ _ (Spine.Six.flip4FB carry
    pullF pullB meet nest eTFB _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _))
    (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _
    _ _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (nest _ _ _ _ _)))))) (Base6.trans meet nest pullF (Base6.symm
    meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (carry _ _ _ _
    (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT _))) (Base6.n23 carry pullF pullB meet
    nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet
    nest _ _ (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.symm meet nest
    pullF (Base6.exch_of carry pullF pullB meet nest eFBT _)))) (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))))
    (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
    (MetaClose.k1 carry pullF pullB meet nest _ _ (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest
    pullF (carry _ _ _ _ (Spine.Six.flip4FB carry pullF pullB meet nest eTBF _)) (Base6.symm meet nest pullF (nest _ _
    _ _ _))))) (Spine.Six.flip6FB carry pullF pullB meet nest (Spine.Centre.lapF (F := F) (B := T) (T := B) carry
    pullF pullB meet nest eTBF eTFB eFTB T) _))) (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF
    pullB meet nest _ _ _ _ _))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (carry _ _ _ _
    (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest
    _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (nest _ _ _ _ _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (nest _ _ _ _
    _))))))))))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _) (Base6.trans
    meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))))
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))) (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.symm meet nest pullF (nest _ _ _ _ _))) (Base6.symm meet nest
    pullF (nest _ _ _ _ _))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.symm
    meet nest pullF (nest _ _ _ _ _))) (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest
    (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT T) _)))))) (Base6.symm meet nest pullF (Base6.n23
    carry pullF pullB meet nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ _ _
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet nest pullF (Base6.n23
    carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (Spine.Centre.lapB carry pullF pullB
    meet nest eFTB eBFT eFBT T) _) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (nest _ _ _ _ _)) (nest _ _ _ _ _)))
    (nest _ _ _ _ _)))) (nest _ _ _ _ _)) (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))
    (Base6.symm meet nest pullF (nest _ _ _ _ _))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
    nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _
    _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF pullB
    meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet
    nest (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT T) _)) (MetaClose.k1 carry pullF pullB meet
    nest _ _ (nest _ _ _ _ _))))))) (Base6.trans meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest
    (Spine.Centre.lapF (F := F) (B := T) (T := B) carry pullF pullB meet nest eTBF eTFB eFTB T) _) (MetaClose.k1 carry
    pullF pullB meet nest _ _ (MetaClose.k1 carry pullF pullB meet nest _ _ (nest _ _ _ _ _))))))) (Base6.symm meet
    nest pullF (nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
    pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry
    pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.symm meet nest
    pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB _))) (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (nest _ _ _ _ _))))) (Spine.Six.flip4FB
    carry pullF pullB meet nest eFBT _)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _
    (nest _ _ _ _ _)) (nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _
    _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT _) (MetaClose.k1 carry pullF
    pullB meet nest _ _ (Base6.trans meet nest pullF (nest _ _ _ _ _) (carry _ _ _ _ (Base6.n23 carry pullF pullB meet
    nest _ _ _ _ _))))) (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _
    _)))) (nest _ _ _ _ _)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (carry _ _
    _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF h) (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _)))))))
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (nest
    _ _ _ _ _)) (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.symm meet nest pullF (Base6.exch_of carry pullF
    pullB meet nest eTBF _))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)
    (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))))))))
    (Base6.symm meet nest pullF (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _))))) (nest _ _ _ _ _))
    (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB
    meet nest _ _ (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _
    _))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Spine.Centre.lapF (F := F) (B := T) (T := B) carry pullF pullB meet nest eTBF eTFB eFTB _)) (MetaClose.k3 carry
    pullF pullB meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans
    meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet
    nest pullF (nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
    pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _)))))) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _
    _ _ _ _)))))) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (nest _ _ _ _ _)
    (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _
    _ _ _ _) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
    (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
    meet nest _ _ (Spine.Centre.lapF (F := F) (B := T) (T := B) carry pullF pullB meet nest eTBF eTFB eFTB _))
    (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _)))) (Base6.symm meet nest pullF (Spine.Centre.lapF
    carry pullF pullB meet nest eBTF eBFT eFBT _))))) (Base6.symm meet nest pullF (nest _ _ _ _ _)))))))) (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (nest _ _
    _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))
    (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.n23 carry pullF pullB meet nest
    _ _ _ _ _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eTBF _)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
    nest _ _ _ _ _)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry
    pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _
    (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.trans meet nest
    pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
    meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Centre.lapF (F := F) (B := T) (T := B) carry
    pullF pullB meet nest eTBF eTFB eFTB _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
    pullF pullB meet nest _ _ _ _ _)) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT _)) (MetaClose.k3 carry pullF pullB
    meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _
    _ _ _)) (carry _ _ _ _ (Base6.symm meet nest pullF (nest _ _ _ _ _))))))))) (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (carry
    _ _ _ _ (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB
    meet nest _ _ _ _ _) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB _))))))
    (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB
    meet nest _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))) (Base6.symm meet nest pullF (Base6.exch_of
    carry pullF pullB meet nest eBFT _)))) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF
    _)))) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB _)))) (Base6.n23 carry pullF
    pullB meet nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Spine.Centre.lapF (F := F) (B := T) (T := B) carry
    pullF pullB meet nest eTBF eTFB eFTB _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _
    _ _ _ _))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _
    _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (carry _ _ _ _ (Base6.symm meet
    nest pullF (nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _))
    (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (nest _ _ _ _ _))))))) (Base6.symm meet
    nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))) (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF
    pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3
    carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
    pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _))
    (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
    carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _)))))))))) (Base6.trans meet
    nest pullF (carry _ _ _ _ (Base6.exch_of carry pullF pullB meet nest eBTF _)) (Base6.symm meet nest pullF (nest _
    _ _ _ _)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _
    _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _
    (Spine.Six.flip6FB carry pullF pullB meet nest (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T)
    _)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF
    (nest _ _ _ _ _))))))) (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest
    (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _))) (Base6.trans meet nest pullF (MetaClose.k1
    carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest
    _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (nest _ _ _ _ _))))) (Base6.trans meet nest pullF (nest _
    _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))) (Base6.trans meet nest pullF (nest _ _ _ _ _)
    (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))) (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
    (Spine.Centre.lapF (F := F) (B := T) (T := B) carry pullF pullB meet nest eTBF eTFB eFTB _) (MetaClose.k3 carry
    pullF pullB meet nest _ _ (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (Base6.n23
    carry pullF pullB meet nest _ _ _ _ _)))))) (Base6.symm meet nest pullF (Spine.Centre.lapF (F := F) (B := T) (T :=
    B) carry pullF pullB meet nest eTBF eTFB eFTB _))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
    meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
    meet nest _ _ _ _ _)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans meet nest pullF
    (carry _ _ _ _ (Base6.trans meet nest pullF (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _)
    (MetaClose.k3 carry pullF pullB meet nest _ _ (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB
    meet nest _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))) (Base6.symm meet nest pullF (Spine.Centre.lapB
    carry pullF pullB meet nest eFTB eBFT eFBT _))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet
    nest _ _ (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (carry _ _ _ _ (Base6.symm meet
    nest pullF (nest _ _ _ _ _))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))
    (Base6.symm meet nest pullF (nest _ _ _ _ _)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest
    _ _ _ _ _)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB
    meet nest (Spine.Centre.lapF (F := F) (B := T) (T := B) carry pullF pullB meet nest eTBF eTFB eFTB T) _)))
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))) (Base6.trans meet nest pullF
    (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.exch_of carry
    pullF pullB meet nest eFBT _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _
    _ _ _ _)))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans meet
    nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
    pullB meet nest _ _ (Base6.trans meet nest pullF hz (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
    nest _ _ _ _ _)))) (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _
    _)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))) (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _))
    (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF _)) (MetaClose.k3 carry pullF pullB
    meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _
    _ _ _)) (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.symm meet nest pullF (nest _ _ _ _ _))) (Base6.symm
    meet nest pullF (nest _ _ _ _ _)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
    pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.symm meet nest pullF (nest _
    _ _ _ _))) (Base6.symm meet nest pullF (nest _ _ _ _ _))))))) (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))))
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
    meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (carry _ _ _ _
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF _))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))
    (Base6.symm meet nest pullF (nest _ _ _ _ _))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (nest _ _ _ _ _) (carry _ _ _ _ (Spine.Six.flip4FB carry pullF pullB
    meet nest eFTB _))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry
    pullF pullB meet nest _ _ (Base6.symm meet nest pullF (nest _ _ _ _ _))))))))) (Base6.trans meet nest pullF
    (Spine.Six.flip6FB carry pullF pullB meet nest (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _)
    (MetaClose.k1 carry pullF pullB meet nest _ _ (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest
    (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT T) _)) (MetaClose.k1 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (nest _ _ _ _ _)) (nest _ _ _ _ _))))
    (Base6.trans meet nest pullF (nest _ _ _ _ _) (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.trans meet nest
    pullF (Spine.Six.flip6FB carry pullF pullB meet nest (Spine.Centre.lapF (F := F) (B := T) (T := B) carry pullF
    pullB meet nest eTBF eTFB eFTB T) _) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (Spine.Centre.lapF (F := F) (B := T) (T
    := B) carry pullF pullB meet nest eTBF eTFB eFTB T) _)) (MetaClose.k1 carry pullF pullB meet nest _ _
    (MetaClose.k1 carry pullF pullB meet nest _ _ (nest _ _ _ _ _)))))) (Base6.trans meet nest pullF (nest _ _ _ _ _)
    (MetaClose.k1 carry pullF pullB meet nest _ _ (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest
    pullF (carry _ _ _ _ (Spine.Six.flip6FB carry pullF pullB meet nest (Spine.Centre.lapF carry pullF pullB meet nest
    eBTF eBFT eFBT T) _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1
    carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _))
    (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _
    _ _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (nest _ _ _ _
    _)))))))))))))))))))))) (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest
    (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _))) (Base6.trans meet nest pullF (MetaClose.k1
    carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (nest _
    _ _ _ _)) (nest _ _ _ _ _))) (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest
    _ _ _ _ _))))))) (nest _ _ _ _ _)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry
    pullF pullB meet nest _ _ (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _
    _ _ _)))) (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF
    pullB meet nest eFBT _) (MetaClose.k1 carry pullF pullB meet nest _ _ (nest _ _ _ _ _)))) (Base6.n23 carry pullF
    pullB meet nest _ _ _ _ _))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (nest _ _ _ _ _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k3 carry
    pullF pullB meet nest _ _ (Spine.Six.flip4FB carry pullF pullB meet nest eFBT _)) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (carry _ _ _ _ (Base6.symm meet
    nest pullF (nest _ _ _ _ _))))))) (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet
    nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _
    _ _ _ (Spine.Six.flip4FB carry pullF pullB meet nest eFBT _)) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF pullB meet
    nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _))
    (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (nest _ _ _
    _ _))) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB _)))) (Base6.trans meet
    nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (nest _ _ _ _ _)) (Base6.trans meet nest pullF (nest _ _
    _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))))) (Base6.trans meet nest pullF (Base6.trans meet nest
    pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (MetaClose.k3 carry pullF pullB meet nest _ _ (MetaClose.k3
    carry pullF pullB meet nest _ _ (MetaClose.k3 carry pullF pullB meet nest _ _ (MetaClose.k3 carry pullF pullB meet
    nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of
    carry pullF pullB meet nest eTBF _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
    pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _)))) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF _)) (Base6.trans meet nest pullF
    (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))))))) (MetaClose.k1 carry pullF pullB meet
    nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest
    (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _)) (MetaClose.k1 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (nest _ _ _ _
    _)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB
    meet nest _ _ (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _
    _))))))) (Base6.trans meet nest pullF (nest _ _ _ _ _) (carry _ _ _ _ (Base6.n23 carry pullF pullB meet nest _ _ _
    _ _))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF
    pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))) (Base6.trans
    meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT _) (MetaClose.k1 carry pullF pullB meet nest _
    _ (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
    nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (nest _ _ _ _ _)))))))))) (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest
    pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.n23
    carry pullF pullB meet nest _ _ _ _ _))))))))) (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet
    nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k1 carry pullF pullB meet nest _ _
    (MetaClose.k3 carry pullF pullB meet nest _ _ (MetaClose.k3 carry pullF pullB meet nest _ _ (MetaClose.k3 carry
    pullF pullB meet nest _ _ (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (carry _ _ _
    _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF _))
    (nest _ _ _ _ _))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3
    carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry
    pullF pullB meet nest eTBF _)) (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet
    nest _ _ _ _ _))))))))))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `zyzyx ~ xyxyz` and `U ~ W`, for the words `U` and `W` of `stage1_c2`, tie the letters `x` and `y` -/
theorem letters_c2 (h : K (tri B F (tri B F T)) (tri T F (tri T F B)))
    (hj : K (tri T T (tri T T (tri T T (tri F F (tri B B (tri T T (tri B B T)))))))
      (tri T B (tri B T (tri T B (tri B T (tri B B (tri T T (tri B B B)))))))) :
    K T F :=
  -- the premise with `y` and `z` exchanged, by the cube of `x`: `yzyzx ~ xzxzy`
  have hx : K (tri F B (tri F B T)) (tri T B (tri T B F)) :=
    (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet
      nest pullF eFTB) (Base6.symm meet nest pullF eBTF) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm
      meet nest pullF eFTB) (Base6.symm meet nest pullF eBTF) (Base6.refl meet nest pullF (tri T T (tri T T T))) T) T)
      (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri T T (tri T T T))) (Base6.symm
      meet nest pullF eBTF) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri T T (tri
      T T T))) (Base6.symm meet nest pullF eBTF) (Base6.symm meet nest pullF eFTB) T) T) h)
  -- `xxzzxxzyz ~ yxzzxxzzx`, from `U ~ W`, in the context `x` _ `zzxxzzz`
  have h9 : K (tri (tri T T (tri B B T)) T (tri B F B)) (tri F (tri T B B) (tri T T (tri B B T))) :=
    (Spine.Six.midpull carry pullF pullB meet nest (a := T) (b := (tri B B (tri T T (tri B B B)))) (Base6.trans meet
      nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm
      meet nest pullF (nest _ _ _ _ _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
      pullF pullB meet nest _ _ _ _ _)) (carry _ _ _ _ (Spine.Six.flip4FB carry pullF pullB meet nest eFBT _))))
      (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF
      (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF
      (Base6.exch_of carry pullF pullB meet nest eBTF _) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
      meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _
      _ _ _ _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Spine.Six.flip4FB carry
      pullF pullB meet nest eFBT _)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _
      _)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _))
      (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
      nest eFTB _)))) (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _
      _))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))) (Base6.trans meet nest
      pullF (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans
      meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.symm meet nest pullF (Base6.exch_of
      carry pullF pullB meet nest eTBF _))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _
      _ _ _) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (nest _ _ _ _ _)))))
      (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet nest pullF (carry _ _ _ _ (Spine.Six.flip4FB
      carry pullF pullB meet nest eBTF _)) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
      (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
      meet nest eFBT _)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
      (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF
      pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF _)
      (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))
      (Base6.symm meet nest pullF (nest _ _ _ _ _)))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
      nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (Base6.exch_of carry
      pullF pullB meet nest eTFB _))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)
      (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF
      (Base6.exch_of carry pullF pullB meet nest eBTF _))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
      meet nest _ _ _ _ _))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans
      meet nest pullF (carry _ _ _ _ (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB _)))
      (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
      meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _
      _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (MetaClose.k3 carry pullF pullB meet nest _ _
      (MetaClose.k3 carry pullF pullB meet nest _ _ (MetaClose.k3 carry pullF pullB meet nest _ _ (MetaClose.k3 carry
      pullF pullB meet nest _ _ (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _
      _ _ _ _)))))))) (Base6.trans meet nest pullF hj (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
      meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.symm meet nest
      pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.symm meet nest pullF (Base6.n23 carry pullF
      pullB meet nest _ _ _ _ _)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))))
      (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))
      (carry _ _ _ _ (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))))
  -- `zyzxxyz ~ xyzyzxx`, from `xxzzxxzyz ~ yxzzxxzzx`, in the context `xxzzxx` _
  have h7 : K (tri (tri B F B) T (tri T F B)) (tri T F (tri B (tri F B T) T)) :=
    (pullF (tri T T (tri B B T)) T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
      nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest
      pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans
      meet nest pullF h9 (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.symm meet
      nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.symm meet nest pullF (Base6.n23 carry
      pullF pullB meet nest _ _ _ _ _))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest _ _ _ _
      _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
      pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
      (Base6.exch_of carry pullF pullB meet nest eBTF _)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
      meet nest _ _ _ _ _))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Base6.symm
      meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFTB _))))) (Base6.n23 carry pullF pullB meet
      nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
      (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF
      (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (nest _ _ _ _ _)) (Base6.symm meet
      nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans meet nest pullF (Base6.symm meet
      nest pullF (nest _ _ _ _ _)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _
      (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Base6.trans meet nest pullF
      (Spine.Six.flip4FB carry pullF pullB meet nest eTBF _) (nest _ _ _ _ _)))) (nest _ _ _ _ _)))) (Base6.trans meet
      nest pullF (Base6.trans meet nest pullF (carry _ _ _ _ (nest _ _ _ _ _)) (Base6.n23 carry pullF pullB meet nest
      _ _ _ _ _)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest
      pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans meet nest pullF
      (Base6.exch_of carry pullF pullB meet nest eTBF _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans
      meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (carry _ _ _ _
      (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT _)))))))))) (Base6.n23 carry pullF
      pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _
      (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (MetaClose.k3 carry pullF pullB meet
      nest _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans meet nest pullF (Spine.Centre.lapB
      carry pullF pullB meet nest eFTB eBFT eFBT _) (MetaClose.k3 carry pullF pullB meet nest _ _ (MetaClose.k3 carry
      pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
      meet nest _ _ _ _ _)) (carry _ _ _ _ (Base6.exch_of carry pullF pullB meet nest eTFB _)))))))) (Base6.exch_of
      carry pullF pullB meet nest eFTB _))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3
      carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
      pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
      meet nest _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (Base6.n23 carry
      pullF pullB meet nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
      pullF pullB meet nest _ _ _ _ _)) (carry _ _ _ _ (Base6.exch_of carry pullF pullB meet nest eBTF _))))
      (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF
      (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF
      (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest
      _ _ _ _ _))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest
      pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Spine.Six.flip4FB carry pullF pullB meet nest eTFB _)))
      (nest _ _ _ _ _)))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))
      (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _))
      (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF
      (Base6.exch_of carry pullF pullB meet nest eBTF _))) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))
      (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.trans meet nest
      pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.symm meet nest pullF (Base6.exch_of carry pullF
      pullB meet nest eBTF _)))) (Base6.symm meet nest pullF (nest _ _ _ _ _))))))) (Base6.symm meet nest pullF
      (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
      (nest _ _ _ _ _)) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))))
  -- `xxzxzyx ~ zyzxxyz`, from the premise exchanged and `zyzxxyz ~ xyzyzxx`, in the context _ `xxxx`
  have h1 : K (tri T (tri T B (tri T B F)) T) (tri (tri B F B) T (tri T F B)) :=
    (pullB T (tri T T T) _ _ (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (carry _ _ _ _
      (Base6.symm meet nest pullF hx)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)
      (Base6.symm meet nest pullF h7)))))
  -- `xzyzxyy ~ yxzzxxz`, from the premise and `xxzxzyx ~ zyzxxyz`, in the context _ `yzyx`
  have h2 : K (tri (tri T (tri B F B) T) F F) (tri F (tri T (tri B B T) T) B) :=
    (pullB (tri F B F) T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
      (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.symm meet nest
      pullF (Base6.exch_of carry pullF pullB meet nest eTFB _))) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))
      (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
      (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Base6.symm meet nest pullF
      (Spine.Six.flip4FB carry pullF pullB meet nest eBFT _))) (Base6.trans meet nest pullF (nest _ _ _ _ _)
      (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
      (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Base6.trans
      meet nest pullF (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF h1) (Base6.trans meet
      nest pullF (carry _ _ _ _ (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))
      (Base6.symm meet nest pullF (nest _ _ _ _ _))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
      nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest
      pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (Base6.symm meet nest
      pullF (nest _ _ _ _ _)) (Spine.Six.flip4FB carry pullF pullB meet nest eTFB _)))))) (Base6.trans meet nest pullF
      (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _
      _ _ _ _))) (Base6.symm meet nest pullF (nest _ _ _ _ _))) (Base6.trans meet nest pullF (Base6.symm meet nest
      pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.n23
      carry pullF pullB meet nest _ _ _ _ _) (Base6.exch_of carry pullF pullB meet nest eBFT _))))))) (Base6.trans
      meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
      nest _ _ (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB _))) (Base6.trans meet nest
      pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (nest _ _ _ _ _))) (Base6.trans meet nest pullF (carry _
      _ _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Base6.symm meet nest pullF
      (Spine.Six.flip4FB carry pullF pullB meet nest eBTF _)))) (Base6.trans meet nest pullF (Base6.symm meet nest
      pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _)))))
      (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _
      (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ _ _ (nest _ _ _ _ _)) (Base6.n23 carry
      pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _
      (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBTF _))) (Base6.symm meet nest pullF
      (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))) (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23
      carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3
      carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)
      (Base6.symm meet nest pullF h))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))
      (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Base6.symm meet nest pullF
      (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))))))
  -- `xzyxzzxxz ~ yzxxyzxyy`, from `zyzxxyz ~ xyzyzxx` and `xxzxzyx ~ zyzxxyz`, in the context `xxz` _ `x`
  have h3 : K (tri (tri T B F) T (tri B B (tri T T B))) (tri (tri F B T) (tri T F B) (tri T F F)) :=
    (Spine.Six.midpull carry pullF pullB meet nest (a := (tri T T B)) (b := T) (Base6.trans meet nest pullF
      (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
      pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (nest _ _ _ _
      _) h1))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Base6.trans meet nest pullF
      (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest _
      _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (MetaClose.k3 carry
      pullF pullB meet nest _ _ (Spine.Six.flip4FB carry pullF pullB meet nest eFBT _)) (Base6.symm meet nest pullF
      (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))) (nest _ _ _ _ _)))) (Base6.trans meet nest pullF
      (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB
      meet nest _ _ (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.symm meet
      nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB _))))) (Base6.trans meet nest pullF (Base6.symm meet
      nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (Base6.symm meet nest
      pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.n23
      carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _
      _ (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF _))) (Base6.symm meet nest
      pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))))))) (Base6.trans meet nest pullF (Base6.trans meet
      nest pullF (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))
      (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.exch_of carry pullF pullB meet
      nest eBTF _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k3 carry
      pullF pullB meet nest _ _ (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))))
      (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
      pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.exch_of carry pullF pullB meet
      nest eBTF _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (nest _ _ _ _ _)
      (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))
      (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB
      meet nest eBTF _) (nest _ _ _ _ _)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _
      _) (Base6.exch_of carry pullF pullB meet nest eFTB _))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest
      pullF (nest _ _ _ _ _)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans
      meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest _ _ _ _ _) (carry _ _ _ _ (nest
      _ _ _ _ _))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry
      pullF pullB meet nest _ _ (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet nest pullF (carry _ _
      _ _ (nest _ _ _ _ _)) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))) (Base6.trans meet nest pullF
      (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF _) (MetaClose.k3 carry pullF pullB
      meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (nest _ _ _ _ _))
      (Base6.trans meet nest pullF (Base6.symm meet nest pullF h7) (nest _ _ _ _ _))))) (Base6.trans meet nest pullF
      (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest
      _ _ _ _ _)))))) (nest _ _ _ _ _)))))))
  -- `xyxyx ~ zxxxz`, from `xzyzxyy ~ yxzzxxz` and `xzyxzzxxz ~ yzxxyzxyy`, in the context _ `xxyzxyyx`
  have h4 : K (tri T F (tri T F T)) (tri B T (tri T T B)) :=
    (pullB (tri T (tri T (tri F B T) F) F) T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF
      (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
      (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest
      _ _ _ _ _)))) (nest _ _ _ _ _)) (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.trans meet nest pullF
      (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans
      meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB _) (MetaClose.k3 carry pullF pullB meet nest _ _
      (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
      pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))) (Base6.trans meet nest pullF
      (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
      _ _ _ _ _))) h2)))))) (nest _ _ _ _ _))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ _
      _ (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB _) (Base6.trans meet nest pullF
      (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF
      (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF
      (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans
      meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet
      nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) h3) (Base6.trans meet nest pullF
      (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))) (Base6.symm meet nest pullF (Base6.n23
      carry pullF pullB meet nest _ _ _ _ _))))) (Base6.symm meet nest pullF (nest _ _ _ _ _))) (Base6.trans meet nest
      pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
      meet nest eBTF _))) (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
      pullF pullB meet nest _ _ _ _ _)) (carry _ _ _ _ (nest _ _ _ _ _))))))))
  -- `xyz ~ zxx`, from `xyxyx ~ zxxxz` and the premise, in the context `xyxy` _
  have h5 : K (tri T F B) (tri B T T) :=
    (pullF T (tri F T F) _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
      (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF
      (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet
      nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) h4)))) (Base6.trans meet nest pullF (nest _ _ _ _
      _) (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF
      (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
      (Base6.exch_of carry pullF pullB meet nest eFTB _)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
      meet nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Base6.trans
      meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBTF _)) (nest _ _ _
      _ _))))) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Base6.trans meet
      nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (Spine.Six.flip4FB carry
      pullF pullB meet nest eFTB _))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
      pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _)))) (Base6.trans meet nest pullF
      (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ h) (nest _ _ _ _ _)) (Base6.trans
      meet nest pullF (carry _ _ _ _ (Base6.symm meet nest pullF (nest _ _ _ _ _))) (Base6.n23 carry pullF pullB meet
      nest _ _ _ _ _))))))
  -- the collapse form of `xyz ~ zxx`
  Collapse.Six.col3_TFB_BTT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h5

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `zyxyx ~ xyzyz` gives `[U y U] ~ [W y W]`, `U = x^6 y x z z x x z z y`, `W = x x y x x y y x x y z z x x x`: the
premise is used twice -/
theorem stage1_c6 (h : K (tri B F (tri T F T)) (tri T F (tri B F B))) :
    K (tri (tri T T (tri T T (tri T T (tri F T (tri B B (tri T T (tri B B F)))))))
        F (tri T T (tri T T (tri T T (tri F T (tri B B (tri T T (tri B B F))))))))
      (tri (tri T T (tri F T (tri T F (tri F T (tri T F (tri B B (tri T T T)))))))
        F (tri T T (tri F T (tri T F (tri F T (tri T F (tri B B (tri T T T)))))))) :=
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _
    _ _ _ _)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _
    _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))))) (nest _ _ _ _ _)) (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet
    nest _ _ (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))
    (Base6.symm meet nest pullF (nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
    carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _)))) (Base6.symm meet nest
    pullF (Spine.Six.flip6FB carry pullF pullB meet nest (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT
    T) _))) (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))))))
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _))
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans meet nest pullF
    (carry _ _ _ _ (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT _))) (Base6.trans
    meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k1 carry pullF pullB meet nest _ _
    (Base6.symm meet nest pullF (nest _ _ _ _ _))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (nest _ _ _ _ _) (carry _ _ _ _ (Base6.symm meet nest pullF (Base6.exch_of carry
    pullF pullB meet nest eTFB _)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)
    (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (carry _ _
    _ _ (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _)))) (Base6.n23
    carry pullF pullB meet nest _ _ _ _ _))) (Base6.symm meet nest pullF (nest _ _ _ _ _)))) (nest _ _ _ _ _))))
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.trans meet nest pullF
    (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.symm meet nest pullF (nest _ _ _ _ _))))
    (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBFT _)))) (Base6.n23 carry pullF pullB
    meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet
    nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))
    (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _))) (Base6.trans meet nest pullF (Base6.symm meet
    nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _
    _ _ _))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF
    pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
    nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _)))))) (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTBF _) (MetaClose.k1 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
    (MetaClose.k1 carry pullF pullB meet nest _ _ (nest _ _ _ _ _)) (nest _ _ _ _ _))) (nest _ _ _ _ _))))
    (Base6.trans meet nest pullF (nest _ _ _ _ _) (carry _ _ _ _ (Spine.Six.flip4FB carry pullF pullB meet nest eTBF
    _))))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet
    nest pullF (nest _ _ _ _ _))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
    pullB meet nest _ _ (Base6.symm meet nest pullF (nest _ _ _ _ _))) (Base6.symm meet nest pullF (Spine.Six.flip4FB
    carry pullF pullB meet nest eBFT _))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.trans meet nest
    pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.symm meet
    nest pullF (nest _ _ _ _ _)))) (Spine.Six.flip6FB carry pullF pullB meet nest (Spine.Centre.lapB carry pullF pullB
    meet nest eFTB eBFT eFBT T) _))) (Base6.symm meet nest pullF (nest _ _ _ _ _))))) (Spine.Six.flip4FB carry pullF
    pullB meet nest eTFB _))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
    pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
    nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ _ _ (MetaClose.k1 carry pullF pullB
    meet nest _ _ (Spine.Six.flip4FB carry pullF pullB meet nest eFTB _))) (Base6.symm meet nest pullF (nest _ _ _ _
    _))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (nest
    _ _ _ _ _))) (Spine.Six.flip4FB carry pullF pullB meet nest eBTF _)))) (Spine.Six.flip4FB carry pullF pullB meet
    nest eTFB _)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (nest _ _ _ _ _)) (Base6.trans
    meet nest pullF (nest _ _ _ _ _) (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Spine.Six.flip4FB carry pullF pullB meet nest eBTF _)) (nest _ _ _ _ _))))) (Base6.trans meet nest pullF
    (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
    meet nest _ _ (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBTF _))) (Base6.symm
    meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))) (Base6.trans meet nest pullF (nest _ _ _ _
    _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))) (nest _ _ _ _ _)) (Base6.trans meet nest pullF (Base6.n23
    carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest
    _ _ _ _ _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF h) (Base6.symm meet nest pullF (Base6.n23
    carry pullF pullB meet nest _ _ _ _ _))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _
    _ _ _))))))) (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _
    (Base6.symm meet nest pullF (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _))) (Base6.symm meet
    nest pullF (nest _ _ _ _ _))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
    pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (carry _ _ _ _ (Spine.Six.flip4FB carry pullF pullB meet
    nest eTFB _)) (Base6.symm meet nest pullF (nest _ _ _ _ _)))))) (Base6.trans meet nest pullF (Base6.trans meet
    nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet
    nest _ _ _ _ _))) (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.exch_of carry pullF pullB meet nest eBFT _))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF pullB meet
    nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _
    (Base6.symm meet nest pullF (nest _ _ _ _ _))) (Spine.Six.flip6FB carry pullF pullB meet nest (Spine.Centre.lapF
    (F := F) (B := T) (T := B) carry pullF pullB meet nest eTBF eTFB eFTB T) _)) (Base6.trans meet nest pullF
    (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
    nest _ _ (nest _ _ _ _ _)) (nest _ _ _ _ _))) (Base6.trans meet nest pullF (nest _ _ _ _ _) (carry _ _ _ _
    (Base6.trans meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (Spine.Centre.lapB carry pullF pullB
    meet nest eFTB eBFT eFBT T) _) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
    (MetaClose.k1 carry pullF pullB meet nest _ _ (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.symm meet nest
    pullF (nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF
    pullB meet nest (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _)) (MetaClose.k1 carry pullF
    pullB meet nest _ _ (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (Spine.Centre.lapF
    (F := F) (B := T) (T := B) carry pullF pullB meet nest eTBF eTFB eFTB T) _))))))))))))))) (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))
    (Base6.trans meet nest pullF (carry _ _ _ _ (Spine.Six.flip4FB carry pullF pullB meet nest eTFB _)) (Base6.symm
    meet nest pullF (nest _ _ _ _ _)))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (carry _ _ _ _ (Base6.symm meet
    nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT _))))))))) (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23
    carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
    (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
    meet nest eFBT _))))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (MetaClose.k1
    carry pullF pullB meet nest _ _ (carry _ _ _ _ (MetaClose.k1 carry pullF pullB meet nest _ _ (MetaClose.k1 carry
    pullF pullB meet nest _ _ (MetaClose.k1 carry pullF pullB meet nest _ _ (MetaClose.k1 carry pullF pullB meet nest
    _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans
    meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet nest
    pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.symm meet nest pullF (Base6.exch_of carry pullF
    pullB meet nest eBTF _))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
    meet nest _ _ _ _ _)) (carry _ _ _ _ (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet nest pullF
    (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
    meet nest eFTB _))))))))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
    pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))))) (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (nest _ _ _
    _ _))) (Spine.Six.flip6FB carry pullF pullB meet nest (Spine.Centre.lapF (F := F) (B := T) (T := B) carry pullF
    pullB meet nest eTBF eTFB eFTB T) _)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (nest _ _ _ _ _)) (nest _ _ _ _ _)))
    (Base6.trans meet nest pullF (nest _ _ _ _ _) (carry _ _ _ _ (Base6.trans meet nest pullF (Spine.Six.flip6FB carry
    pullF pullB meet nest (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _) (MetaClose.k1 carry
    pullF pullB meet nest _ _ (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest
    (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _))))))))) (nest _ _ _ _ _)) (Base6.trans meet
    nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF (MetaClose.k3 carry
    pullF pullB meet nest _ _ (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _)) (Base6.n23 carry pullF
    pullB meet nest _ _ _ _ _))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
    pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (Spine.Centre.lapB carry pullF
    pullB meet nest eFTB eBFT eFBT _))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _
    _))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Base6.trans meet nest pullF
    (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
    nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF
    pullB meet nest _ _ (Base6.symm meet nest pullF (nest _ _ _ _ _))))) (Spine.Six.flip6FB carry pullF pullB meet
    nest (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _))) (Base6.trans meet nest pullF
    (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (nest _ _
    _ _ _) (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Spine.Six.flip4FB carry pullF pullB meet nest eFBT _)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
    pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
    nest _ _ (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (nest _ _ _ _ _)) (nest _ _ _
    _ _))) (nest _ _ _ _ _)) (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.trans meet nest pullF (MetaClose.k1
    carry pullF pullB meet nest _ _ (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (nest _
    _ _ _ _)))) (Spine.Six.flip6FB carry pullF pullB meet nest (Spine.Centre.lapF carry pullF pullB meet nest eBTF
    eBFT eFBT T) _))) (Base6.symm meet nest pullF (nest _ _ _ _ _))))) (Spine.Six.flip4FB carry pullF pullB meet nest
    eTBF _)))) (Base6.symm meet nest pullF (nest _ _ _ _ _))))) (Spine.Six.flip4FB carry pullF pullB meet nest eFTB
    _)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (nest _ _ _ _ _)) (nest _ _ _ _
    _))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBTF _) (Base6.trans meet nest pullF
    (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
    nest _ _ (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (carry _ _ _ _ (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
    (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (nest _ _ _ _ _)) (Base6.trans meet nest
    pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.symm
    meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (Spine.Centre.lapF carry pullF pullB meet nest eBTF
    eBFT eFBT T) _))))))) (Base6.symm meet nest pullF (nest _ _ _ _ _))) (Base6.trans meet nest pullF (MetaClose.k1
    carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.symm meet nest pullF (Base6.n23
    carry pullF pullB meet nest _ _ _ _ _))) (Base6.symm meet nest pullF (nest _ _ _ _ _)))) (Spine.Six.flip4FB carry
    pullF pullB meet nest eFTB _)))) (Spine.Six.flip4FB carry pullF pullB meet nest eTBF _))) (nest _ _ _ _ _))) (nest
    _ _ _ _ _))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ _ _ (Spine.Six.flip4FB carry
    pullF pullB meet nest eFTB _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))) (Base6.trans meet nest pullF
    (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _
    _ _)) (Spine.Six.flip4FB carry pullF pullB meet nest eBTF _))) (nest _ _ _ _ _))))) (Base6.n23 carry pullF pullB
    meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet
    nest pullF (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF h) (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))))))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))
    (Base6.symm meet nest pullF (nest _ _ _ _ _))))))) (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF
    pullB meet nest eFTB _) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest _ _ (Spine.Six.flip4FB carry pullF pullB meet nest eFTB _)) (Base6.trans
    meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (carry _ _ _ _
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Base6.trans meet nest pullF
    (Spine.Six.flip4FB carry pullF pullB meet nest eBTF _) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (nest _ _ _ _ _)) (nest
    _ _ _ _ _)) (Base6.trans meet nest pullF (carry _ _ _ _ (Spine.Six.flip4FB carry pullF pullB meet nest eBTF _))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF pullB meet
    nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Spine.Six.flip4FB carry pullF
    pullB meet nest eBTF _)))))))))))))))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _
    _ _))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest _ _ _ _ _) (carry _ _ _ _ (Base6.trans
    meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF _) (Base6.trans meet nest pullF (Base6.symm meet
    nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))))))
    (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet
    nest eFBT _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (nest _ _ _ _ _)) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eBTF _))))))) (nest _
    _ _ _ _)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _
    (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.symm meet nest pullF
    (Spine.Centre.lapF (F := F) (B := T) (T := B) carry pullF pullB meet nest eTBF eTFB eFTB _))))) (Base6.trans meet
    nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
    pullB meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet
    nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
    meet nest _ _ _ _ _))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))) (Base6.symm meet nest pullF
    (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (carry _ _ _ _ (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _)) (MetaClose.k1 carry pullF pullB
    meet nest _ _ (Base6.symm meet nest pullF (nest _ _ _ _ _)))) (Base6.trans meet nest pullF (nest _ _ _ _ _)
    (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.symm meet nest pullF (Spine.Centre.lapF carry pullF pullB meet
    nest eBTF eBFT eFBT _))) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (nest _ _ _ _
    _))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest _ _ _ _ _)
    (carry _ _ _ _ (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _))) (Base6.trans meet nest pullF
    (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF (nest _ _ _ _ _) (carry _ _ _ _
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip6FB carry
    pullF pullB meet nest (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _)) (Base6.trans meet nest
    pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB
    meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest _ _ _ _ _) (carry _ _ _ _
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _))
    (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
    carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))))) (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eTFB _)) (nest _ _ _ _ _)))))
    (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB
    meet nest eTFB _))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))))
    (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))) (nest _ _ _ _
    _))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet nest
    pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.exch_of carry pullF pullB meet nest eFBT _))))
    (Base6.symm meet nest pullF (nest _ _ _ _ _))))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB
    meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _
    _ _ _) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.n23 carry pullF pullB
    meet nest _ _ _ _ _)) (Base6.exch_of carry pullF pullB meet nest eFBT _))) (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
    carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.exch_of carry pullF
    pullB meet nest eBTF _)) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))) (Base6.exch_of carry pullF pullB
    meet nest eBTF _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest
    _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))))) (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))))))
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
    nest _ _ (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF
    pullB meet nest _ _ (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet nest pullF (Base6.n23 carry
    pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (nest
    _ _ _ _ _) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry
    pullF pullB meet nest _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))))) (MetaClose.k3 carry pullF
    pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3
    carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)
    (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest
    _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB
    meet nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.n23 carry
    pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (nest
    _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))))))))))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `zyxyx ~ xyzyz` and `U ~ W`, for the words `U` and `W` of `stage1_c6`, tie the letters `x` and `y` -/
theorem letters_c6 (h : K (tri B F (tri T F T)) (tri T F (tri B F B)))
    (hj : K (tri T T (tri T T (tri T T (tri F T (tri B B (tri T T (tri B B F)))))))
      (tri T T (tri F T (tri T F (tri F T (tri T F (tri B B (tri T T T)))))))) :
    K T F :=
  -- the premise with `x` and `y` exchanged, by the cube of `z`: `zxyxy ~ yxzxz`
  have hz : K (tri B T (tri F T F)) (tri F T (tri B T B)) :=
    (Spine.Six.catalyst carry pullF pullB meet nest (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet
      nest pullF (tri B B (tri B B B))) (Base6.symm meet nest pullF eTBF) (Spine.Six.conj_tri carry pullF pullB meet
      nest (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF eTBF) (Base6.symm meet nest pullF eFBT) B) B)
      (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.symm meet nest pullF eFBT) (Base6.symm meet nest pullF
      eTBF) (Spine.Six.conj_tri carry pullF pullB meet nest (Base6.refl meet nest pullF (tri B B (tri B B B)))
      (Base6.symm meet nest pullF eTBF) (Base6.refl meet nest pullF (tri B B (tri B B B))) B) B) h)
  -- `xyxzzxxzz ~ zxxzzxxzy`, from `U ~ W`, in the context `xxxxx` _ `y`
  have h9 : K (tri T (tri F T B) (tri B T (tri T B B))) (tri B T (tri (tri T B B) T (tri T B F))) :=
    (Spine.Six.midpull carry pullF pullB meet nest (a := T) (b := F) (pullF T T _ _ (pullF T T _ _ (Base6.trans meet
      nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (MetaClose.k3 carry pullF pullB meet nest _ _
      (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB
      meet nest _ _ (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet nest pullF (Base6.n23 carry pullF
      pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.n23
      carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.n23 carry pullF
      pullB meet nest _ _ _ _ _)))))))))) (Base6.trans meet nest pullF hj (MetaClose.k3 carry pullF pullB meet nest _
      _ (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
      (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
      (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF
      (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF
      (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
      (nest _ _ _ _ _)) (Spine.Six.flip4FB carry pullF pullB meet nest eBTF _)))) (Base6.symm meet nest pullF
      (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.trans
      meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Spine.Six.flip4FB
      carry pullF pullB meet nest eBTF _)) (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet nest pullF
      (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.exch_of carry pullF pullB meet nest eFTB _)))))
      (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Base6.exch_of carry pullF
      pullB meet nest eFTB _) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))
      (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans meet nest pullF
      (carry _ _ _ _ (Base6.exch_of carry pullF pullB meet nest eFTB _)) (Base6.n23 carry pullF pullB meet nest _ _ _
      _ _)))) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB _) (MetaClose.k3 carry
      pullF pullB meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.symm
      meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.symm meet nest pullF (Base6.n23 carry
      pullF pullB meet nest _ _ _ _ _))))))))))))
  -- `xyzzxyx ~ zzxyxyz`, from `xyxzzxxzz ~ zxxzzxxzy`, in the context _ `zzxxzz`
  have h7 : K (tri (tri T F B) B (tri T F T)) (tri (tri B (tri B T F) T) F B) :=
    (pullB B (tri B T (tri T B B)) _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
      nest pullF (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))
      (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (nest _
      _ _ _ _) h9)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))) (Base6.trans meet
      nest pullF (Base6.trans meet nest pullF (nest _ _ _ _ _) (carry _ _ _ _ (Base6.exch_of carry pullF pullB meet
      nest eFBT _))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _
      _ _ _ _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF
      pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
      (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _
      _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _)))) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))
      (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
      (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB _)) (Base6.trans meet nest pullF
      (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest
      _ _ _ _ _))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))) (Base6.trans
      meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry
      pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB
      meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))))) (Base6.trans meet nest pullF (Base6.symm
      meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFTB _)) (MetaClose.k1 carry pullF pullB meet
      nest _ _ (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
      (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.exch_of carry pullF pullB meet nest eTBF _)))
      (Base6.trans meet nest pullF (nest _ _ _ _ _) (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.symm meet nest
      pullF (nest _ _ _ _ _)) (Spine.Six.flip4FB carry pullF pullB meet nest eBFT _)))))))))))))) (Base6.trans meet
      nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23
      carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))) (Base6.trans meet nest
      pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB
      meet nest _ _ (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (nest _ _ _ _ _))))
      (Base6.symm meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest (Spine.Centre.lapB carry pullF pullB
      meet nest eFTB eBFT eFBT T) _)))) (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest
      eTBF _)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _
      _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest
      pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (nest _ _ _ _ _)) (nest _ _ _ _ _)) (Base6.trans meet nest
      pullF (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF
      pullB meet nest eFBT _)) (nest _ _ _ _ _))) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans
      meet nest pullF (Base6.trans meet nest pullF (nest _ _ _ _ _) (carry _ _ _ _ (Base6.symm meet nest pullF
      (Spine.Six.flip4FB carry pullF pullB meet nest eTFB _)))) (Base6.trans meet nest pullF (Base6.symm meet nest
      pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _)))))
      (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
      pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.trans
      meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (Base6.exch_of carry
      pullF pullB meet nest eTFB _))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _
      _))))) (nest _ _ _ _ _)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)
      (MetaClose.k3 carry pullF pullB meet nest _ _ (Spine.Six.flip4FB carry pullF pullB meet nest eFBT _))))
      (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _))
      (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans meet nest pullF
      (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Spine.Six.flip4FB
      carry pullF pullB meet nest eFBT _))) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))) (nest _ _ _ _ _))
      (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF
      (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet
      nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))))
  -- `zyxzxzz ~ xyzzxyx`, from the premise exchanged and `xyzzxyx ~ zzxyxyz`, in the context _ `xxxx`
  have h1 : K (tri B (tri F T (tri B T B)) B) (tri (tri T F B) B (tri T F T)) :=
    (pullB T (tri T T T) _ _ (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans
      meet nest pullF (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF hz) (Base6.symm meet
      nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))) (Base6.symm meet nest pullF (nest _ _ _ _ _)))
      (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF
      (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.symm meet nest pullF h7)))))
  -- `yyzxyxz ~ xzzxxzy`, from the premise and `zyxzxzz ~ xyzzxyx`, in the context `zyxy` _
  have h2 : K (tri F F (tri B (tri T F T) B)) (tri T (tri B (tri B T T) B) F) :=
    (pullF B (tri F T F) _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
      (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))
      (carry _ _ _ _ (Spine.Six.flip4FB carry pullF pullB meet nest eTFB _))) (Base6.trans meet nest pullF (Base6.symm
      meet nest pullF (nest _ _ _ _ _)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _
      (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)
      (Base6.exch_of carry pullF pullB meet nest eBFT _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
      (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))))) (nest _ _ _
      _ _)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry
      pullF pullB meet nest _ _ _ _ _)) (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF h1)
      (Base6.symm meet nest pullF (nest _ _ _ _ _))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
      nest _ _ _ _ _) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Spine.Six.flip4FB
      carry pullF pullB meet nest eTBF _)) (nest _ _ _ _ _))))) (Base6.trans meet nest pullF (Base6.trans meet nest
      pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (MetaClose.k3 carry pullF
      pullB meet nest _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans meet nest pullF (Base6.symm
      meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB _)) (Base6.trans meet nest pullF (MetaClose.k3
      carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
      pullF (Base6.exch_of carry pullF pullB meet nest eBFT _)) (MetaClose.k3 carry pullF pullB meet nest _ _
      (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF
      pullB meet nest _ _ _ _ _)) (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _
      _ _ _ _) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT _) (Base6.symm meet nest
      pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))) (Base6.trans meet nest pullF (Base6.symm meet nest
      pullF (nest _ _ _ _ _)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _
      (Base6.exch_of carry pullF pullB meet nest eFBT _)) (nest _ _ _ _ _)))))) (Base6.trans meet nest pullF
      (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest
      _ _ _ _ _))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))) (Base6.trans
      meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry
      pullF pullB meet nest _ _ (Base6.symm meet nest pullF h))) (Base6.trans meet nest pullF (nest _ _ _ _ _)
      (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.symm meet nest pullF (nest _ _ _ _ _))) (Base6.n23 carry
      pullF pullB meet nest _ _ _ _ _)))))))
  -- `xzzxxzyxz ~ yyzxyzzxy`, from `xyzzxyx ~ zzxyxyz` and `zyxzxzz ~ xyzzxyx`, in the context _ `xzzx`
  have h3 : K (tri (tri (tri T B B) T T) (tri B F T) B) (tri F F (tri B (tri T F B) (tri B T F))) :=
    (pullB (tri T B B) T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
      (Base6.trans meet nest pullF (nest _ _ _ _ _) (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.symm meet nest
      pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (nest _ _ _ _ _) h1))))
      (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (nest _ _ _ _ _))) (Base6.trans
      meet nest pullF (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.symm meet nest pullF (Base6.exch_of carry
      pullF pullB meet nest eBTF _))) (Base6.symm meet nest pullF (nest _ _ _ _ _))) (Base6.trans meet nest pullF
      (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet
      nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.exch_of carry pullF pullB meet nest eTBF
      _)))) (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))
      (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k3 carry pullF
      pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
      (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet
      nest _ _ (Spine.Six.flip4FB carry pullF pullB meet nest eFTB _)) (nest _ _ _ _ _))) (Base6.trans meet nest pullF
      (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans
      meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (carry _ _ _ _
      (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT _))
      (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)))))))
      (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _))
      (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))
      (carry _ _ _ _ (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.trans meet nest pullF (Base6.n23 carry pullF
      pullB meet nest _ _ _ _ _) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF _)))))))
      (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF
      (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet
      nest _ _ _ _ _) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT _)))) (nest _ _ _ _
      _)))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans meet nest
      pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.symm
      meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT _))))) (Base6.trans meet nest pullF (Base6.trans
      meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (nest _ _ _ _ _))
      (Base6.trans meet nest pullF (carry _ _ _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23
      carry pullF pullB meet nest _ _ _ _ _) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
      eFBT _))) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (Base6.trans meet nest
      pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _
      _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB
      meet nest _ _ (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))) (Base6.trans meet
      nest pullF (Base6.symm meet nest pullF h7) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _
      _ _ _ _)))))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))))) (Base6.trans
      meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Base6.symm meet nest pullF (Base6.n23 carry pullF
      pullB meet nest _ _ _ _ _))))))))
  -- `zyzyz ~ xzzzx`, from `yyzxyxz ~ xzzxxzy` and `xzzxxzyxz ~ yyzxyzzxy`, in the context `yyzxyzz` _ `x`
  have h4 : K (tri B F (tri B F B)) (tri (tri T B B) B T) :=
    (Spine.Six.midpull carry pullF pullB meet nest (a := (tri (tri F F (tri B T F)) B B)) (b := T) (Base6.trans meet
      nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Base6.trans meet nest
      pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF
      (Spine.Six.flip4FB carry pullF pullB meet nest eTBF _)) (MetaClose.k1 carry pullF pullB meet nest _ _
      (Base6.trans meet nest pullF (Base6.trans meet nest pullF (nest _ _ _ _ _) (Base6.n23 carry pullF pullB meet
      nest _ _ _ _ _)) (Base6.trans meet nest pullF (MetaClose.k3 carry pullF pullB meet nest _ _ (nest _ _ _ _ _))
      h2))))) (Base6.symm meet nest pullF (nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Base6.trans meet nest
      pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF
      (Spine.Six.flip4FB carry pullF pullB meet nest eTBF _)) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF
      pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB
      meet nest _ _ (Base6.symm meet nest pullF (nest _ _ _ _ _))) (Base6.trans meet nest pullF (nest _ _ _ _ _)
      (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF
      (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _))))))
      (Base6.trans meet nest pullF (Base6.trans meet nest pullF h3 (MetaClose.k3 carry pullF pullB meet nest _ _
      (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _))
      (Base6.symm meet nest pullF (nest _ _ _ _ _))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
      (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest _ _ _ _ _)))))) (nest _ _ _
      _ _)))) (nest _ _ _ _ _)) (Base6.trans meet nest pullF (carry _ _ _ _ (Spine.Six.flip4FB carry pullF pullB meet
      nest eFBT _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF (MetaClose.k3 carry
      pullF pullB meet nest _ _ (Base6.symm meet nest pullF (nest _ _ _ _ _))) (Base6.trans meet nest pullF
      (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest
      _ _ _ _ _)))))))))
  -- `yzz ~ zxy`, from `zyzyz ~ xzzzx` and the premise exchanged, in the context _ `xyzzzx`
  have h5 : K (tri F B B) (tri B T F) :=
    (pullB (tri T F B) (tri B B T) _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet
      nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (carry _ _ _ _
      (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest eFBT _) (Base6.symm meet nest pullF
      h4)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (nest _ _ _ _ _)) (Base6.trans meet nest pullF
      (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.symm meet nest pullF (Spine.Six.flip4FB carry pullF pullB
      meet nest eTBF _))) (nest _ _ _ _ _)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ _ _
      (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF _))) (Base6.trans meet nest pullF
      (Base6.symm meet nest pullF (nest _ _ _ _ _)) (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet
      nest pullF (nest _ _ _ _ _) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)
      (Base6.symm meet nest pullF hz)))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _
      _) (Base6.trans meet nest pullF (MetaClose.k1 carry pullF pullB meet nest _ _ (Base6.trans meet nest pullF
      (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (nest
      _ _ _ _ _)))) (nest _ _ _ _ _))))))
  -- the collapse form of `yzz ~ zxy`
  Collapse.Six.col3_FBB_BTF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h5

end Lines

end Collapse5
end Tristar3

#print axioms Tristar3.Collapse5.stage1_c2
#print axioms Tristar3.Collapse5.letters_c2
#print axioms Tristar3.Collapse5.stage1_c6
#print axioms Tristar3.Collapse5.letters_c6
