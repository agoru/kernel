module

prelude
public import Base6
public import CubeClosings
public import SixSpine
/-! Named ties at the frame of the cubes, over the eleven lines (`results/src/orbits/gen_orbits.py`): each tie below is the image under the cube level, every letter to its cube, of a tie apart at the letters (a separation in Q6, not a theorem): `p q p ~ r r r` (`zzz_*`), the braid `p q p ~ q p q` (`braid_*`), `p p q p p ~ q^5` (`y5_*`), (G*) `p^2 q^2 ~ q^2 p^2` (`gstar_*`), (P54) `p^2 q^2 r^2 ~ p^6` (`p54_*`) and (P162) `R p^2 R p^4 ~ p^2 R p^4 R` with `R = p^3 q^3` (`p162_*`). All chains, each a path of the exchanges and of the laps of `CubeClosings` inside words, each family at every member of its permutation family. The members of `zzz_*` and `braid_*` restate chains of the kernel, named in their docstrings; in `braid_*` and `gstar_*` three members are the other three with their sides swapped. No axiom, no `Init`.

A theorem whose statement is that of a theorem before it (in this file or in one it imports) read at a
relabelling of the letters `F`, `B`, `T`, its word variables put to words and its sides possibly exchanged, over
lines among its own, is that theorem applied (one application: the letters relabelled, each exchange as its
image, each word variable as its word, under `Base6.symm` when the sides are exchanged), unless its own proof
is as short or shorter; where it has a doc comment, that comment names the theorem it is read from.
-/

set_option linter.unusedVariables false

@[expose] public section

namespace Tristar3
namespace CubeShadows

/-- the image of F B F ~ T T T at the cubes: F^3 B^3 F^3 a w ~ T^9 a w (restates `Spine.Kernel.hub9_yyyzzzyyy`) (`Spine.Kernel.hub9_yyyzzzyyy`, the same statement) -/
theorem zzz_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri F F (tri F B (tri B B (tri F F (tri F a w))))) (tri T T (tri T T (tri T T (tri T T (tri T a w))))) :=
  (Spine.Kernel.hub9_yyyzzzyyy tri F B T K carry pullF pullB eFTB eTFB eFBT meet nest a w)

/-- the image of F T F ~ B B B at the cubes: F^3 T^3 F^3 a w ~ B^9 a w (restates `Spine.Kernel.hub9_yyyxxxyyy`) (`Spine.Kernel.hub9_yyyxxxyyy`, the same statement) -/
theorem zzz_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri F F (tri F T (tri T T (tri F F (tri F a w))))) (tri B B (tri B B (tri B B (tri B B (tri B a w))))) :=
  (Spine.Kernel.hub9_yyyxxxyyy tri F B T K carry pullF pullB eBTF eTFB eTBF meet nest a w)

/-- the image of B F B ~ T T T at the cubes: B^3 F^3 B^3 a w ~ T^9 a w (restates `Spine.Kernel.hub9_zzzyyyzzz`) (`Spine.Kernel.hub9_xxxyyyxxx` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem zzz_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri B B (tri B F (tri F F (tri B B (tri B a w))))) (tri T T (tri T T (tri T T (tri T T (tri T a w))))) :=
  (Spine.Kernel.hub9_xxxyyyxxx tri F T B K carry pullF pullB eFBT eBFT eFTB meet nest a w)

/-- the image of B T B ~ F F F at the cubes: B^3 T^3 B^3 a w ~ F^9 a w (restates `Spine.Kernel.hub9_zzzxxxzzz`) (`Spine.Kernel.hub9_xxxzzzxxx` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem zzz_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri B B (tri B T (tri T T (tri B B (tri B a w))))) (tri F F (tri F F (tri F F (tri F F (tri F a w))))) :=
  (Spine.Kernel.hub9_xxxzzzxxx tri F T B K carry pullF pullB eFBT eBFT eFTB meet nest a w)

/-- the image of T F T ~ B B B at the cubes: T^3 F^3 T^3 a w ~ B^9 a w (restates `Spine.Kernel.hub9_xxxyyyxxx`) (`Spine.Kernel.hub9_xxxyyyxxx`, the same statement) -/
theorem zzz_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri T T (tri T F (tri F F (tri T T (tri T a w))))) (tri B B (tri B B (tri B B (tri B B (tri B a w))))) :=
  (Spine.Kernel.hub9_xxxyyyxxx tri F B T K carry pullF pullB eFTB eTFB eFBT meet nest a w)

/-- the image of T B T ~ F F F at the cubes: T^3 B^3 T^3 a w ~ F^9 a w (restates `Spine.Kernel.hub9_xxxzzzxxx`) (`Spine.Kernel.hub9_xxxzzzxxx`, the same statement) -/
theorem zzz_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri T T (tri T B (tri B B (tri T T (tri T a w))))) (tri F F (tri F F (tri F F (tri F F (tri F a w))))) :=
  (Spine.Kernel.hub9_xxxzzzxxx tri F B T K carry pullF pullB eFTB eTFB eFBT meet nest a w)

/-- the braid at the cubes, the image of F B F ~ B F B: F^3 B^3 F^3 a w ~ B^3 F^3 B^3 a w (restates `Spine.Kernel.braid_yz`) (`Spine.Kernel.braid_xy` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem braid_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri F F (tri F B (tri B B (tri F F (tri F a w))))) (tri B B (tri B F (tri F F (tri B B (tri B a w))))) :=
  (Spine.Kernel.braid_xy tri B T F K carry pullF pullB eTFB eFBT meet nest a w)

/-- the braid at the cubes, the image of F T F ~ T F T: F^3 T^3 F^3 a w ~ T^3 F^3 T^3 a w (restates `Spine.Kernel.braid_xy` with its sides swapped and `Layout.braid_cubes`) (`Spine.Kernel.braid_xy` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem braid_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri F F (tri F T (tri T T (tri F F (tri F a w))))) (tri T T (tri T F (tri F F (tri T T (tri T a w))))) :=
  (Spine.Kernel.braid_xy tri T B F K carry pullF pullB eBFT eFTB meet nest a w)

/-- the braid at the cubes, the image of B F B ~ F B F: B^3 F^3 B^3 a w ~ F^3 B^3 F^3 a w (restates `Spine.Kernel.braid_yz` with its sides swapped) (`Spine.Kernel.braid_xy` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem braid_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri B B (tri B F (tri F F (tri B B (tri B a w))))) (tri F F (tri F B (tri B B (tri F F (tri F a w))))) :=
  (Spine.Kernel.braid_xy tri F T B K carry pullF pullB eTBF eBFT meet nest a w)

/-- the braid at the cubes, the image of B T B ~ T B T: B^3 T^3 B^3 a w ~ T^3 B^3 T^3 a w (restates `Spine.Kernel.braid_zx`) (`Spine.Kernel.braid_xy` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem braid_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri B B (tri B T (tri T T (tri B B (tri B a w))))) (tri T T (tri T B (tri B B (tri T T (tri T a w))))) :=
  (Spine.Kernel.braid_xy tri T F B K carry pullF pullB eFBT eBTF meet nest a w)

/-- the braid at the cubes, the image of T F T ~ F T F: T^3 F^3 T^3 a w ~ F^3 T^3 F^3 a w (restates `Spine.Kernel.braid_xy` and `Layout.braid_cubes` with its sides swapped) (`Spine.Kernel.braid_xy`, the same statement) -/
theorem braid_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri T T (tri T F (tri F F (tri T T (tri T a w))))) (tri F F (tri F T (tri T T (tri F F (tri F a w))))) :=
  (Spine.Kernel.braid_xy tri F B T K carry pullF pullB eBTF eTFB meet nest a w)

/-- the braid at the cubes, the image of T B T ~ B T B: T^3 B^3 T^3 a w ~ B^3 T^3 B^3 a w (restates `Spine.Kernel.braid_zx` with its sides swapped) (`Spine.Kernel.braid_xy` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem braid_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri T T (tri T B (tri B B (tri T T (tri T a w))))) (tri B B (tri B T (tri T T (tri B B (tri B a w))))) :=
  (Spine.Kernel.braid_xy tri B F T K carry pullF pullB eFTB eTBF meet nest a w)

/-- the image of F F B F F ~ B^5 at the cubes: F^6 B^3 F^6 a w ~ B^15 a w -/
theorem y5_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri F F (tri F F (tri F F (tri B B (tri B F (tri F F (tri F F (tri F a w)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B a w)))))))) :=
  (Base6.trans meet nest pullF (CubeClosings.lap_FB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri B B (tri B F (tri F F (tri F F (tri F a w)))))) (CubeClosings.cancel_2 carry pullF pullB meet nest T T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F a w))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F a w)))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B F (tri F F (tri F F (tri F a w))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B F (tri F F (tri F F (tri F a w)))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B F (tri F F (tri F F (tri F a w))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F a w)) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F a w) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F a w T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri a w T)))))))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (CubeClosings.lap_FB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri a w T))))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B a w))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B a w)))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri B B (tri B a w))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri B a w)))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B a w))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B a w)) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B a w) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B a w T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.refl meet nest pullF (tri a w T)))))))))))))))))))))))

/-- the image of F F T F F ~ T^5 at the cubes: F^6 T^3 F^6 a w ~ T^15 a w (`y5_FB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem y5_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri F F (tri F F (tri F F (tri T T (tri T F (tri F F (tri F F (tri F a w)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T a w)))))))) :=
  (y5_FB tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest a w)

/-- the image of B B F B B ~ F^5 at the cubes: B^6 F^3 B^6 a w ~ F^15 a w (`y5_FB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem y5_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri B B (tri B B (tri B B (tri F F (tri F B (tri B B (tri B B (tri B a w)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F a w)))))))) :=
  (y5_FB tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest a w)

/-- the image of B B T B B ~ T^5 at the cubes: B^6 T^3 B^6 a w ~ T^15 a w (`y5_FB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem y5_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri B B (tri B B (tri B B (tri T T (tri T B (tri B B (tri B B (tri B a w)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T a w)))))))) :=
  (y5_FB tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest a w)

/-- the image of T T F T T ~ F^5 at the cubes: T^6 F^3 T^6 a w ~ F^15 a w (`y5_FB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem y5_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri T T (tri T T (tri T T (tri F F (tri F T (tri T T (tri T T (tri T a w)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F a w)))))))) :=
  (y5_FB tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest a w)

/-- the image of T T B T T ~ B^5 at the cubes: T^6 B^3 T^6 a w ~ B^15 a w (`y5_FB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem y5_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri T T (tri T T (tri T T (tri B B (tri B T (tri T T (tri T T (tri T a w)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B a w)))))))) :=
  (y5_FB tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest a w)

/-- the image of F^2 B^2 ~ B^2 F^2 at the cubes: F^6 B^6 w ~ B^6 F^6 w -/
theorem gstar_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B w)))))) (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))) :=
  (Base6.trans meet nest pullF (CubeClosings.lap_FB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri B B (tri B B (tri B B w)))) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (CubeClosings.lap_BF tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest w)))))

/-- the image of F^2 T^2 ~ T^2 F^2 at the cubes: F^6 T^6 w ~ T^6 F^6 w (`gstar_FB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem gstar_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri F F (tri F F (tri F F (tri T T (tri T T (tri T T w)))))) (tri T T (tri T T (tri T T (tri F F (tri F F (tri F F w)))))) :=
  (gstar_FB tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the image of B^2 F^2 ~ F^2 B^2 at the cubes: B^6 F^6 w ~ F^6 B^6 w (`gstar_FB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem gstar_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))) (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B w)))))) :=
  (gstar_FB tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the image of B^2 T^2 ~ T^2 B^2 at the cubes: B^6 T^6 w ~ T^6 B^6 w (`gstar_FB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem gstar_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri B B (tri B B (tri B B (tri T T (tri T T (tri T T w)))))) (tri T T (tri T T (tri T T (tri B B (tri B B (tri B B w)))))) :=
  (gstar_FB tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the image of T^2 F^2 ~ F^2 T^2 at the cubes: T^6 F^6 w ~ F^6 T^6 w (`gstar_FB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem gstar_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri T T (tri T T (tri T T (tri F F (tri F F (tri F F w)))))) (tri F F (tri F F (tri F F (tri T T (tri T T (tri T T w)))))) :=
  (gstar_FB tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the image of T^2 B^2 ~ B^2 T^2 at the cubes: T^6 B^6 w ~ B^6 T^6 w (`gstar_FB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem gstar_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri T T (tri T T (tri T T (tri B B (tri B B (tri B B w)))))) (tri B B (tri B B (tri B B (tri T T (tri T T (tri T T w)))))) :=
  (gstar_FB tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the image of (P54), F^2 B^2 T^2 ~ F^6, at the cubes: F^6 B^6 T^6 w ~ F^18 w -/
theorem p54_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B (tri T T (tri T T (tri T T w))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))) :=
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (CubeClosings.lap_BF tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri T T (tri T T (tri T T w))))))) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (CubeClosings.lap_TF tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest w))))))))

/-- the image of (P54), F^2 T^2 B^2 ~ F^6, at the cubes: F^6 T^6 B^6 w ~ F^18 w (`p54_FB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem p54_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri F F (tri F F (tri F F (tri T T (tri T T (tri T T (tri B B (tri B B (tri B B w))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))) :=
  (p54_FB tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the image of (P54), B^2 F^2 T^2 ~ B^6, at the cubes: B^6 F^6 T^6 w ~ B^18 w (`p54_FB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem p54_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri T T (tri T T (tri T T w))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) :=
  (p54_FB tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the image of (P54), B^2 T^2 F^2 ~ B^6, at the cubes: B^6 T^6 F^6 w ~ B^18 w (`p54_FB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem p54_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri B B (tri B B (tri B B (tri T T (tri T T (tri T T (tri F F (tri F F (tri F F w))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) :=
  (p54_FB tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the image of (P54), T^2 F^2 B^2 ~ T^6, at the cubes: T^6 F^6 B^6 w ~ T^18 w (`p54_FB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem p54_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri T T (tri T T (tri T T (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  (p54_FB tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the image of (P54), T^2 B^2 F^2 ~ T^6, at the cubes: T^6 B^6 F^6 w ~ T^18 w (`p54_FB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem p54_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri T T (tri T T (tri T T (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  (p54_FB tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the image of (P162), R F^2 R F^4 ~ F^2 R F^4 R, R = F^3 B^3, at the cubes: F^9 B^9 F^6 F^9 B^9 F^12 w ~ F^6 F^9 B^9 F^12 F^9 B^9 w -/
theorem p162_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))))))))))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))))) :=
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (CubeClosings.lap_FB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))))))))))))))) (Base6.trans meet nest pullF (CubeClosings.cancel_2 carry pullF pullB meet nest T T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F w)))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F w))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F w)) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F w) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F w T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F w T)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (CubeClosings.lap_BF tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F w T)))))))))))))))))))))))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F w)))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F w))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F w)) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F w) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F w T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F w T)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (CubeClosings.lap_FB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F F (tri F F (tri F F w))))))))))))))))))))))))) (Base6.trans meet nest pullF (CubeClosings.cancel_2 carry pullF pullB meet nest T T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri F F (tri F F (tri F F w)))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri F F (tri F F (tri F F w))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F (tri F F (tri F F w)) T) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F w) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F w T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F w T)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (CubeClosings.lap_BF tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F w T)))))))))))))))))))))))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri F F (tri F F (tri F F w))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri F F (tri F F (tri F F w)))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri F F (tri F F (tri F F w))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F (tri F F (tri F F w)) T) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F w) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F w T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F w T)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (CubeClosings.lap_FB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest w))))))))))))))))))))))))) (CubeClosings.cancel_2 carry pullF pullB meet nest T T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri B B w)))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B w))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B w)) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B w) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B w T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.refl meet nest pullF (tri B w T)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (CubeClosings.lap_BF tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri B B (tri B B (tri B B (tri B B (tri B w T)))))))))))))))))))))))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w)))))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w)))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w)))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w)))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w)))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w)))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w))))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w)))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w))))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w)))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w))))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w)))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w))))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w)))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w))))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B w)))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F B (tri B B (tri B B (tri B B (tri B B w))))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri B B (tri B B (tri B B (tri B B w)))) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B (tri B B w))) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B w)) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B w) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B w T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.refl meet nest pullF (tri B w T)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- the image of (P162), R F^2 R F^4 ~ F^2 R F^4 R, R = F^3 T^3, at the cubes: F^9 T^9 F^6 F^9 T^9 F^12 w ~ F^6 F^9 T^9 F^12 F^9 T^9 w (`p162_FB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem p162_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri T T (tri T T (tri T T (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri T T (tri T T (tri T T (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))))))))))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri T T (tri T T (tri T T (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri T T (tri T T (tri T T w))))))))))))))))))))))))))) :=
  (p162_FB tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the image of (P162), R B^2 R B^4 ~ B^2 R B^4 R, R = B^3 F^3, at the cubes: B^9 F^9 B^6 B^9 F^9 B^12 w ~ B^6 B^9 F^9 B^12 B^9 F^9 w (`p162_FB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem p162_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F w))))))))))))))))))))))))))) :=
  (p162_FB tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the image of (P162), R B^2 R B^4 ~ B^2 R B^4 R, R = B^3 T^3, at the cubes: B^9 T^9 B^6 B^9 T^9 B^12 w ~ B^6 B^9 T^9 B^12 B^9 T^9 w (`p162_FB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem p162_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B T (tri T T (tri T T (tri T T (tri T T (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B T (tri T T (tri T T (tri T T (tri T T (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B T (tri T T (tri T T (tri T T (tri T T (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B T (tri T T (tri T T (tri T T (tri T T w))))))))))))))))))))))))))) :=
  (p162_FB tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the image of (P162), R T^2 R T^4 ~ T^2 R T^4 R, R = T^3 F^3, at the cubes: T^9 F^9 T^6 T^9 F^9 T^12 w ~ T^6 T^9 F^9 T^12 T^9 F^9 w (`p162_FB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem p162_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri T T (tri T T (tri T T (tri T T (tri T F (tri F F (tri F F (tri F F (tri F F (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T F (tri F F (tri F F (tri F F (tri F F (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))))))))))))))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T F (tri F F (tri F F (tri F F (tri F F (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T F (tri F F (tri F F (tri F F (tri F F w))))))))))))))))))))))))))) :=
  (p162_FB tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the image of (P162), R T^2 R T^4 ~ T^2 R T^4 R, R = T^3 B^3, at the cubes: T^9 B^9 T^6 T^9 B^9 T^12 w ~ T^6 T^9 B^9 T^12 T^9 B^9 w (`p162_FB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem p162_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri T T (tri T T (tri T T (tri T T (tri T B (tri B B (tri B B (tri B B (tri B B (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T B (tri B B (tri B B (tri B B (tri B B (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))))))))))))))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T B (tri B B (tri B B (tri B B (tri B B (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))))) :=
  (p162_FB tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

end CubeShadows
end Tristar3
#print axioms Tristar3.CubeShadows.zzz_FB
#print axioms Tristar3.CubeShadows.zzz_FT
#print axioms Tristar3.CubeShadows.zzz_BF
#print axioms Tristar3.CubeShadows.zzz_BT
#print axioms Tristar3.CubeShadows.zzz_TF
#print axioms Tristar3.CubeShadows.zzz_TB
#print axioms Tristar3.CubeShadows.braid_FB
#print axioms Tristar3.CubeShadows.braid_FT
#print axioms Tristar3.CubeShadows.braid_BF
#print axioms Tristar3.CubeShadows.braid_BT
#print axioms Tristar3.CubeShadows.braid_TF
#print axioms Tristar3.CubeShadows.braid_TB
#print axioms Tristar3.CubeShadows.y5_FB
#print axioms Tristar3.CubeShadows.y5_FT
#print axioms Tristar3.CubeShadows.y5_BF
#print axioms Tristar3.CubeShadows.y5_BT
#print axioms Tristar3.CubeShadows.y5_TF
#print axioms Tristar3.CubeShadows.y5_TB
#print axioms Tristar3.CubeShadows.gstar_FB
#print axioms Tristar3.CubeShadows.gstar_FT
#print axioms Tristar3.CubeShadows.gstar_BF
#print axioms Tristar3.CubeShadows.gstar_BT
#print axioms Tristar3.CubeShadows.gstar_TF
#print axioms Tristar3.CubeShadows.gstar_TB
#print axioms Tristar3.CubeShadows.p54_FB
#print axioms Tristar3.CubeShadows.p54_FT
#print axioms Tristar3.CubeShadows.p54_BF
#print axioms Tristar3.CubeShadows.p54_BT
#print axioms Tristar3.CubeShadows.p54_TF
#print axioms Tristar3.CubeShadows.p54_TB
#print axioms Tristar3.CubeShadows.p162_FB
#print axioms Tristar3.CubeShadows.p162_FT
#print axioms Tristar3.CubeShadows.p162_BF
#print axioms Tristar3.CubeShadows.p162_BT
#print axioms Tristar3.CubeShadows.p162_TF
#print axioms Tristar3.CubeShadows.p162_TB
