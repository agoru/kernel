module

prelude
public import SpineSix
public import Ties

/-! The reversal of a premise at words self-dual at one letter, over the prelude's lines, as one
application of the spine's catalyst. The cube `T T T` carries each letter across it (`carry_T`, `carry_F`,
`carry_B`: a line, read backwards at the word, or reflexivity; each line a closed tie at the cube's letter, read
at every word by `Base6.exch_of`), and a word letter by letter (`conj_tri`, once for each act written
in the word); the catalyst then takes the premise `u ~ v` to `τ(u) ~ τ(v)`, `τ` the twist at `T` (exchanging `F` and
`B`). The instance is the article's: `[F T B] ~ [[F T B] T [F T B]]`, of counts three and seven, gives
`[B T F] ~ [[B T F] T [B T F]]`. Each other pair of written words self-dual at `T` is one more such application, a
chain at each pair; no theorem here quantifies over the words. No axiom.

A theorem whose statement is that of a theorem before it (in this file or in one it imports) read at a
relabelling of the letters `F`, `B`, `T`, its word variables put to words and its sides possibly exchanged, over
lines among its own, is that theorem applied (one application: the letters relabelled, each exchange as its
image, each word variable as its word, under `Base6.symm` when the sides are exchanged), unless its own proof
is as short or shorter; where it has a doc comment, that comment names the theorem it is read from.
-/

@[expose] public section

namespace Tristar3
namespace Spine
namespace Mirror

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}

/-- the cube of `T` carries `T` to itself: `T T [T T W] ~ T T [T T W]` -/
theorem carry_T (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (W : Word) :
    K (tri T T (tri T T W)) (tri T T (tri T T W)) :=
  Base6.refl meet nest pullF _

/-- the cube of `T` carries `F` to `B`: the line `BTF` read backwards, at the word `W` (`Base6.exch_of`) (`PreludeTies.eBTF_w`, its sides exchanged) -/
theorem carry_F (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (W : Word) :
    K (tri T T (tri T F W)) (tri B T (tri T T W)) :=
  (Base6.symm meet nest pullF (PreludeTies.eBTF_w carry pullF pullB meet nest eBTF W))

/-- the cube of `T` carries `B` to `F`: the line `FTB` read backwards, at the word `W` (`Base6.exch_of`) (`PreludeTies.eBTF_w` read at the relabelling (F, B, T) -> (B, F, T), its sides exchanged) -/
theorem carry_B (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (W : Word) :
    K (tri T T (tri T B W)) (tri F T (tri T T W)) :=
  (Base6.symm meet nest pullF (PreludeTies.eBTF_w carry pullF pullB meet nest eFTB W))

/-- the cube of `T` carries `[F T B]` to `[B T F]` in front of every word -/
theorem carry_FTB (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (W : Word) :
    K (tri T T (tri T (tri F T B) W)) (tri (tri B T F) T (tri T T W)) :=
  Spine.Six.conj_tri carry pullF pullB meet nest (carry_F carry pullF pullB meet nest eBTF W)
    (carry_T pullF meet nest W) (carry_B carry pullF pullB meet nest eFTB W) W

/-- the cube of `T` carries `[[F T B] T [F T B]]` to `[[B T F] T [B T F]]` in front of every word -/
theorem carry_FTB7 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (W : Word) :
    K (tri T T (tri T (tri (tri F T B) T (tri F T B)) W)) (tri (tri (tri B T F) T (tri B T F)) T (tri T T W)) :=
  Spine.Six.conj_tri carry pullF pullB meet nest (carry_FTB carry pullF pullB meet nest eBTF eFTB W)
    (carry_T pullF meet nest W) (carry_FTB carry pullF pullB meet nest eBTF eFTB W) W

/-- At the article's instance: the premise `[F T B] ~ [[F T B] T [F T B]]` gives its reversal
`[B T F] ~ [[B T F] T [B T F]]`, by the catalyst at the cube of `T` -/
theorem mirror_FTB (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (h : K (tri F T B) (tri (tri F T B) T (tri F T B))) : K (tri B T F) (tri (tri B T F) T (tri B T F)) :=
  Spine.Six.catalyst carry pullF pullB meet nest (carry_FTB carry pullF pullB meet nest eBTF eFTB T)
    (carry_FTB7 carry pullF pullB meet nest eBTF eFTB T) h

end Mirror
end Spine
end Tristar3
