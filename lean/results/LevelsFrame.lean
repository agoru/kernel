module

prelude
public import SpineCentre
public import SpinePow
public import SpineFrames
public import SixSpine

/-! The cube clauses at the levels by the frame lemmas, over the eleven lines
(`results/src/levels/gen_levels_frame.py`), each a corollary: at 3 and 5 the clause of SixSpine with the same
statement read at a relabelling (`Spine.Kernel.colour_F_yx`, `Spine.Kernel.lv5F_yx`), from 7 on the lap shift
`Spine.Frames.frame_shift` of the clause six levels below (`lvl{m}_{b}{a}`, `m` odd from 3 to 21, the statements of
`LinearLevels.lvl{m}_{b}{a}` word for word, proved there by derivations of another shape).
Then the six clauses at the frame of the letters inside one act `[q a q⁵]` at each letter `q`, by the conjugation
`Spine.Frames.frame_conj` (`star_{q}_{p}{a}`), one act further in at each letter `s` (`star_{s}{q}_{p}{a}`), and
two families read at a frame by one application each, the frame's six closed ties in place of the exchanges: the
level 5 clauses at the level 7 frame (`lvl5at7_{p}{q}`) and the cube clauses at the frame `[s a s⁵]` of each letter
`s` (`lvl3at{s}_{p}{q}`). All chains, each family at every member. No axiom, no
`Init`.

A theorem whose statement is that of a theorem before it (in this file or in one it imports) read at a
relabelling of the letters `F`, `B`, `T`, its word variables put to words and its sides possibly exchanged, over
lines among its own, is that theorem applied (one application: the letters relabelled, each exchange as its
image, each word variable as its word, under `Base6.symm` when the sides are exchanged), unless its own proof
is as short or shorter; where it has a doc comment, that comment names the theorem it is read from.
-/

set_option linter.unusedVariables false

@[expose] public section

namespace Tristar3
namespace LevelsFrame

/-- the level 3, front `F`, pivot `B` (`Spine.Kernel.colour_F_yx` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem lvl3_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F F) (tri B B B) (tri (tri B B B) (tri B B B) w)) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri T T T) w)) :=
  (Spine.Kernel.colour_F_yx tri F T B K carry pullF pullB eTBF eFBT meet nest w)

/-- the level 3, front `F`, pivot `T` (`Spine.Kernel.colour_F_yx`, the same statement) -/
theorem lvl3_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F F) (tri T T T) (tri (tri T T T) (tri T T T) w)) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri B B B) w)) :=
  Spine.Kernel.colour_F_yx tri F B T K carry pullF pullB eBTF eFTB meet nest w

/-- the level 3, front `B`, pivot `F` (`Spine.Kernel.colour_F_yx` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem lvl3_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B B) (tri F F F) (tri (tri F F F) (tri F F F) w)) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri T T T) w)) :=
  (Spine.Kernel.colour_F_yx tri B T F K carry pullF pullB eTFB eBFT meet nest w)

/-- the level 3, front `B`, pivot `T` (`Spine.Kernel.colour_F_yx` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem lvl3_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B B) (tri T T T) (tri (tri T T T) (tri T T T) w)) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri F F F) w)) :=
  (Spine.Kernel.colour_F_yx tri B F T K carry pullF pullB eFTB eBTF meet nest w)

/-- the level 3, front `T`, pivot `F` (`Spine.Kernel.colour_F_yx` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem lvl3_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T T) (tri F F F) (tri (tri F F F) (tri F F F) w)) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri B B B) w)) :=
  (Spine.Kernel.colour_F_yx tri T B F K carry pullF pullB eBFT eTFB meet nest w)

/-- the level 3, front `T`, pivot `B` (`Spine.Kernel.colour_F_yx` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem lvl3_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T T) (tri B B B) (tri (tri B B B) (tri B B B) w)) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri F F F) w)) :=
  (Spine.Kernel.colour_F_yx tri T F B K carry pullF pullB eFBT eTBF meet nest w)

/-- the level 5, front `F`, pivot `B` (`Spine.Kernel.lv5F_yx` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem lvl5_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) w)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri T T (tri T T T)) w)) :=
  (Spine.Kernel.lv5F_yx tri F T B K carry pullF pullB eTBF eFBT meet nest w)

/-- the level 5, front `F`, pivot `T` (`Spine.Kernel.lv5F_yx`, the same statement) -/
theorem lvl5_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) w)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri B B (tri B B B)) w)) :=
  Spine.Kernel.lv5F_yx tri F B T K carry pullF pullB eBTF eFTB meet nest w

/-- the level 5, front `B`, pivot `F` (`Spine.Kernel.lv5F_yx` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem lvl5_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) w)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri T T (tri T T T)) w)) :=
  (Spine.Kernel.lv5F_yx tri B T F K carry pullF pullB eTFB eBFT meet nest w)

/-- the level 5, front `B`, pivot `T` (`Spine.Kernel.lv5F_yx` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem lvl5_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) w)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri F F (tri F F F)) w)) :=
  (Spine.Kernel.lv5F_yx tri B F T K carry pullF pullB eFTB eBTF meet nest w)

/-- the level 5, front `T`, pivot `F` (`Spine.Kernel.lv5F_yx` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem lvl5_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) w)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri B B (tri B B B)) w)) :=
  (Spine.Kernel.lv5F_yx tri T B F K carry pullF pullB eBFT eTFB meet nest w)

/-- the level 5, front `T`, pivot `B` (`Spine.Kernel.lv5F_yx` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem lvl5_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) w)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri F F (tri F F F)) w)) :=
  (Spine.Kernel.lv5F_yx tri T F B K carry pullF pullB eFBT eTBF meet nest w)

/-- the level 7, front `F`, pivot `B`: the lap shift of the level 1 -/
theorem lvl7_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F (tri F F (tri F F F))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) w)) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri T T (tri T T (tri T T T))) w)) :=
  Spine.Frames.frame_shift carry pullF pullB meet nest eFBT (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eTBF) (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eBTF) w) (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eFBT) (Base6.exch_of carry pullF pullB meet nest eFTB) (Base6.exch_of carry pullF pullB meet nest eBFT) w) (Base6.refl meet nest pullF _) (Base6.refl meet nest pullF _) w

/-- the level 7, front `F`, pivot `T`: the lap shift of the level 1 (`lvl7_FB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem lvl7_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F (tri F F (tri F F F))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) w)) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri B B (tri B B (tri B B B))) w)) :=
  (lvl7_FB tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the level 7, front `B`, pivot `F`: the lap shift of the level 1 (`lvl7_FB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem lvl7_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B (tri B B (tri B B B))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) w)) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri T T (tri T T (tri T T T))) w)) :=
  (lvl7_FB tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the level 7, front `B`, pivot `T`: the lap shift of the level 1 (`lvl7_FB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem lvl7_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B (tri B B (tri B B B))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) w)) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri F F (tri F F (tri F F F))) w)) :=
  (lvl7_FB tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the level 7, front `T`, pivot `F`: the lap shift of the level 1 (`lvl7_FB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem lvl7_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T (tri T T (tri T T T))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) w)) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri B B (tri B B (tri B B B))) w)) :=
  (lvl7_FB tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the level 7, front `T`, pivot `B`: the lap shift of the level 1 (`lvl7_FB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem lvl7_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T (tri T T (tri T T T))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) w)) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri F F (tri F F (tri F F F))) w)) :=
  (lvl7_FB tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the level 9, front `F`, pivot `B`: the lap shift of the level 3 -/
theorem lvl9_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri B B (tri B B (tri B B (tri B B B)))) (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri B B (tri B B (tri B B (tri B B B)))) w)) (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri B B (tri B B (tri B B (tri B B B)))) (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri T T (tri T T (tri T T (tri T T T)))) w)) :=
  Spine.Frames.frame_shift carry pullF pullB meet nest (lvl3_FB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest w) (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eTBF) (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eBTF) w) (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eFBT) (Base6.exch_of carry pullF pullB meet nest eFTB) (Base6.exch_of carry pullF pullB meet nest eBFT) w) (Spine.Frames.selfpass_step carry pullF pullB meet nest (Base6.refl meet nest pullF _)) (Spine.Frames.selfpass_step carry pullF pullB meet nest (Base6.refl meet nest pullF _)) w

/-- the level 9, front `F`, pivot `T`: the lap shift of the level 3 (`lvl9_FB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem lvl9_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri T T (tri T T (tri T T (tri T T T)))) (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri T T (tri T T (tri T T (tri T T T)))) w)) (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri T T (tri T T (tri T T (tri T T T)))) (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri B B (tri B B (tri B B (tri B B B)))) w)) :=
  (lvl9_FB tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the level 9, front `B`, pivot `F`: the lap shift of the level 3 (`lvl9_FB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem lvl9_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri F F (tri F F (tri F F (tri F F F)))) (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri F F (tri F F (tri F F (tri F F F)))) w)) (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri F F (tri F F (tri F F (tri F F F)))) (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri T T (tri T T (tri T T (tri T T T)))) w)) :=
  (lvl9_FB tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the level 9, front `B`, pivot `T`: the lap shift of the level 3 (`lvl9_FB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem lvl9_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri T T (tri T T (tri T T (tri T T T)))) (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri T T (tri T T (tri T T (tri T T T)))) w)) (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri T T (tri T T (tri T T (tri T T T)))) (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri F F (tri F F (tri F F (tri F F F)))) w)) :=
  (lvl9_FB tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the level 9, front `T`, pivot `F`: the lap shift of the level 3 (`lvl9_FB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem lvl9_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri F F (tri F F (tri F F (tri F F F)))) (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri F F (tri F F (tri F F (tri F F F)))) w)) (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri F F (tri F F (tri F F (tri F F F)))) (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri B B (tri B B (tri B B (tri B B B)))) w)) :=
  (lvl9_FB tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the level 9, front `T`, pivot `B`: the lap shift of the level 3 (`lvl9_FB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem lvl9_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri B B (tri B B (tri B B (tri B B B)))) (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri B B (tri B B (tri B B (tri B B B)))) w)) (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri B B (tri B B (tri B B (tri B B B)))) (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri F F (tri F F (tri F F (tri F F F)))) w)) :=
  (lvl9_FB tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the level 11, front `F`, pivot `B`: the lap shift of the level 5 -/
theorem lvl11_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri B B (tri B B (tri B B (tri B B (tri B B B))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri T T (tri T T (tri T T (tri T T (tri T T T))))) w)) :=
  Spine.Frames.frame_shift carry pullF pullB meet nest (lvl5_FB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest w) (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eTBF) (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eBTF) w) (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eFBT) (Base6.exch_of carry pullF pullB meet nest eFTB) (Base6.exch_of carry pullF pullB meet nest eBFT) w) (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Base6.refl meet nest pullF _))) (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Base6.refl meet nest pullF _))) w

/-- the level 11, front `F`, pivot `T`: the lap shift of the level 5 (`lvl11_FB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem lvl11_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri T T (tri T T (tri T T (tri T T (tri T T T))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri B B (tri B B (tri B B (tri B B (tri B B B))))) w)) :=
  (lvl11_FB tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the level 11, front `B`, pivot `F`: the lap shift of the level 5 (`lvl11_FB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem lvl11_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri F F (tri F F (tri F F (tri F F (tri F F F))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri T T (tri T T (tri T T (tri T T (tri T T T))))) w)) :=
  (lvl11_FB tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the level 11, front `B`, pivot `T`: the lap shift of the level 5 (`lvl11_FB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem lvl11_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri T T (tri T T (tri T T (tri T T (tri T T T))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri F F (tri F F (tri F F (tri F F (tri F F F))))) w)) :=
  (lvl11_FB tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the level 11, front `T`, pivot `F`: the lap shift of the level 5 (`lvl11_FB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem lvl11_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri F F (tri F F (tri F F (tri F F (tri F F F))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri B B (tri B B (tri B B (tri B B (tri B B B))))) w)) :=
  (lvl11_FB tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the level 11, front `T`, pivot `B`: the lap shift of the level 5 (`lvl11_FB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem lvl11_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri B B (tri B B (tri B B (tri B B (tri B B B))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri F F (tri F F (tri F F (tri F F (tri F F F))))) w)) :=
  (lvl11_FB tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the level 13, front `F`, pivot `B`: the lap shift of the level 7 -/
theorem lvl13_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) w)) :=
  Spine.Frames.frame_shift carry pullF pullB meet nest (lvl7_FB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest w) (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eTBF) (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eBTF) w) (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eFBT) (Base6.exch_of carry pullF pullB meet nest eFTB) (Base6.exch_of carry pullF pullB meet nest eBFT) w) (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Base6.refl meet nest pullF _)))) (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Base6.refl meet nest pullF _)))) w

/-- the level 13, front `F`, pivot `T`: the lap shift of the level 7 (`lvl13_FB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem lvl13_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) w)) :=
  (lvl13_FB tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the level 13, front `B`, pivot `F`: the lap shift of the level 7 (`lvl13_FB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem lvl13_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) w)) :=
  (lvl13_FB tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the level 13, front `B`, pivot `T`: the lap shift of the level 7 (`lvl13_FB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem lvl13_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) w)) :=
  (lvl13_FB tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the level 13, front `T`, pivot `F`: the lap shift of the level 7 (`lvl13_FB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem lvl13_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) w)) :=
  (lvl13_FB tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the level 13, front `T`, pivot `B`: the lap shift of the level 7 (`lvl13_FB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem lvl13_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) w)) :=
  (lvl13_FB tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the level 15, front `F`, pivot `B`: the lap shift of the level 9 -/
theorem lvl15_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) w)) :=
  Spine.Frames.frame_shift carry pullF pullB meet nest (lvl9_FB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest w) (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eTBF) (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eBTF) w) (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eFBT) (Base6.exch_of carry pullF pullB meet nest eFTB) (Base6.exch_of carry pullF pullB meet nest eBFT) w) (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Base6.refl meet nest pullF _))))) (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Base6.refl meet nest pullF _))))) w

/-- the level 15, front `F`, pivot `T`: the lap shift of the level 9 (`lvl15_FB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem lvl15_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) w)) :=
  (lvl15_FB tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the level 15, front `B`, pivot `F`: the lap shift of the level 9 (`lvl15_FB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem lvl15_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) w)) :=
  (lvl15_FB tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the level 15, front `B`, pivot `T`: the lap shift of the level 9 (`lvl15_FB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem lvl15_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) w)) :=
  (lvl15_FB tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the level 15, front `T`, pivot `F`: the lap shift of the level 9 (`lvl15_FB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem lvl15_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) w)) :=
  (lvl15_FB tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the level 15, front `T`, pivot `B`: the lap shift of the level 9 (`lvl15_FB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem lvl15_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) w)) :=
  (lvl15_FB tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the level 17, front `F`, pivot `B`: the lap shift of the level 11 -/
theorem lvl17_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) w)) :=
  Spine.Frames.frame_shift carry pullF pullB meet nest (lvl11_FB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest w) (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eTBF) (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eBTF) w) (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eFBT) (Base6.exch_of carry pullF pullB meet nest eFTB) (Base6.exch_of carry pullF pullB meet nest eBFT) w) (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Base6.refl meet nest pullF _)))))) (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Base6.refl meet nest pullF _)))))) w

/-- the level 17, front `F`, pivot `T`: the lap shift of the level 11 (`lvl17_FB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem lvl17_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) w)) :=
  (lvl17_FB tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the level 17, front `B`, pivot `F`: the lap shift of the level 11 (`lvl17_FB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem lvl17_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) w)) :=
  (lvl17_FB tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the level 17, front `B`, pivot `T`: the lap shift of the level 11 (`lvl17_FB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem lvl17_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) w)) :=
  (lvl17_FB tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the level 17, front `T`, pivot `F`: the lap shift of the level 11 (`lvl17_FB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem lvl17_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) w)) :=
  (lvl17_FB tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the level 17, front `T`, pivot `B`: the lap shift of the level 11 (`lvl17_FB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem lvl17_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) w)) :=
  (lvl17_FB tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the level 19, front `F`, pivot `B`: the lap shift of the level 13 -/
theorem lvl19_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) w)) :=
  Spine.Frames.frame_shift carry pullF pullB meet nest (lvl13_FB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest w) (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eTBF) (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eBTF) w) (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eFBT) (Base6.exch_of carry pullF pullB meet nest eFTB) (Base6.exch_of carry pullF pullB meet nest eBFT) w) (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Base6.refl meet nest pullF _))))))) (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Base6.refl meet nest pullF _))))))) w

/-- the level 19, front `F`, pivot `T`: the lap shift of the level 13 (`lvl19_FB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem lvl19_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) w)) :=
  (lvl19_FB tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the level 19, front `B`, pivot `F`: the lap shift of the level 13 (`lvl19_FB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem lvl19_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) w)) :=
  (lvl19_FB tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the level 19, front `B`, pivot `T`: the lap shift of the level 13 (`lvl19_FB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem lvl19_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) w)) :=
  (lvl19_FB tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the level 19, front `T`, pivot `F`: the lap shift of the level 13 (`lvl19_FB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem lvl19_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) w)) :=
  (lvl19_FB tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the level 19, front `T`, pivot `B`: the lap shift of the level 13 (`lvl19_FB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem lvl19_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) w)) :=
  (lvl19_FB tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the level 21, front `F`, pivot `B`: the lap shift of the level 15 -/
theorem lvl21_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) w)) :=
  Spine.Frames.frame_shift carry pullF pullB meet nest (lvl15_FB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest w) (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eTBF) (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eBTF) w) (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eFBT) (Base6.exch_of carry pullF pullB meet nest eFTB) (Base6.exch_of carry pullF pullB meet nest eBFT) w) (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Base6.refl meet nest pullF _)))))))) (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Spine.Frames.selfpass_step carry pullF pullB meet nest (Base6.refl meet nest pullF _)))))))) w

/-- the level 21, front `F`, pivot `T`: the lap shift of the level 15 (`lvl21_FB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem lvl21_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) w)) :=
  (lvl21_FB tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the level 21, front `B`, pivot `F`: the lap shift of the level 15 (`lvl21_FB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem lvl21_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) w)) :=
  (lvl21_FB tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the level 21, front `B`, pivot `T`: the lap shift of the level 15 (`lvl21_FB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem lvl21_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) w)) :=
  (lvl21_FB tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the level 21, front `T`, pivot `F`: the lap shift of the level 15 (`lvl21_FB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem lvl21_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) w)) :=
  (lvl21_FB tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the level 21, front `T`, pivot `B`: the lap shift of the level 15 (`lvl21_FB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem lvl21_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) w)) :=
  (lvl21_FB tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the lap of `F` passes `B`, as a row of two words -/
theorem cen_F_B {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) :
    K (tri (tri F F (tri F F F)) F B) (tri B (tri F F (tri F F F)) F) :=
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F B) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F B) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F B)))))) (Base6.trans meet nest pullF (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eTBF) (Base6.exch_of carry pullF pullB meet nest eFTB) B) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (@Spine.Six.midpull Word tri K carry pullF pullB meet nest T T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T B F (tri F F (tri F F F)) T) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F T)))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eTBF) (Base6.exch_of carry pullF pullB meet nest eFTB) T)) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T B B (tri B B (tri B B B)) T) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B B) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B B T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.refl meet nest pullF (tri B B T))))))))))))))))

/-- the lap of `F` passes `T`, as a row of two words (`cen_F_B` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem cen_F_T {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) :
    K (tri (tri F F (tri F F F)) F T) (tri T (tri F F (tri F F F)) F) :=
  (cen_F_B tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest)

/-- the lap of `B` passes `F`, as a row of two words (`cen_F_B` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem cen_B_F {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) :
    K (tri (tri B B (tri B B B)) B F) (tri F (tri B B (tri B B B)) B) :=
  (cen_F_B tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest)

/-- the lap of `B` passes `T`, as a row of two words (`cen_F_B` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem cen_B_T {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) :
    K (tri (tri B B (tri B B B)) B T) (tri T (tri B B (tri B B B)) B) :=
  (cen_F_B tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest)

/-- the lap of `T` passes `F`, as a row of two words (`cen_F_B` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem cen_T_F {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) :
    K (tri (tri T T (tri T T T)) T F) (tri F (tri T T (tri T T T)) T) :=
  (cen_F_B tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest)

/-- the lap of `T` passes `B`, as a row of two words (`cen_F_B` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem cen_T_B {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) :
    K (tri (tri T T (tri T T T)) T B) (tri B (tri T T (tri T T T)) T) :=
  (cen_F_B tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest)

/-- the clause at the frame `[F x F⁵]`, front `F`, pivot `B`: the conjugation of the exchange -/
theorem star_F_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) w)) (tri (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri (tri F B (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) w)) :=
  Spine.Frames.frame_conj carry pullF pullB meet nest eFBT (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_T tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) w

/-- the clause at the frame `[F x F⁵]`, front `F`, pivot `T`: the conjugation of the exchange (`star_F_FB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem star_F_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F F (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) (tri (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) w)) (tri (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) (tri (tri F T (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) w)) :=
  (star_F_FB tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the clause at the frame `[F x F⁵]`, front `B`, pivot `F`: the conjugation of the exchange -/
theorem star_F_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F B (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) w)) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) w)) :=
  Spine.Frames.frame_conj carry pullF pullB meet nest eBFT (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (cen_F_T tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) w

/-- the clause at the frame `[F x F⁵]`, front `B`, pivot `T`: the conjugation of the exchange -/
theorem star_F_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F B (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) (tri (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) w)) (tri (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) (tri (tri F T (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) w)) :=
  Spine.Frames.frame_conj carry pullF pullB meet nest eBTF (cen_F_T tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) w

/-- the clause at the frame `[F x F⁵]`, front `T`, pivot `F`: the conjugation of the exchange (`star_F_BF` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem star_F_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F T (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) w)) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) w)) :=
  (star_F_BF tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the clause at the frame `[F x F⁵]`, front `T`, pivot `B`: the conjugation of the exchange (`star_F_BT` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem star_F_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F T (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) w)) (tri (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri (tri F B (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) w)) :=
  (star_F_BT tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the clause at the frame `[B x B⁵]`, front `F`, pivot `B`: the conjugation of the exchange (`star_F_BF` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem star_B_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B F (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) w)) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) w)) :=
  (star_F_BF tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the clause at the frame `[B x B⁵]`, front `F`, pivot `T`: the conjugation of the exchange (`star_F_BT` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem star_B_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B F (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) (tri (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) w)) (tri (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) (tri (tri B T (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) w)) :=
  (star_F_BT tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the clause at the frame `[B x B⁵]`, front `B`, pivot `F`: the conjugation of the exchange (`star_F_FB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem star_B_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) (tri (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) w)) (tri (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) (tri (tri B F (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) w)) :=
  (star_F_FB tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the clause at the frame `[B x B⁵]`, front `B`, pivot `T`: the conjugation of the exchange (`star_F_FB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem star_B_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B B (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) (tri (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) w)) (tri (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) (tri (tri B T (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) w)) :=
  (star_F_FB tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the clause at the frame `[B x B⁵]`, front `T`, pivot `F`: the conjugation of the exchange (`star_F_BT` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem star_B_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B T (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) (tri (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) w)) (tri (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) (tri (tri B F (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) w)) :=
  (star_F_BT tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the clause at the frame `[B x B⁵]`, front `T`, pivot `B`: the conjugation of the exchange (`star_F_BF` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem star_B_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B T (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) w)) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) w)) :=
  (star_F_BF tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the clause at the frame `[T x T⁵]`, front `F`, pivot `B`: the conjugation of the exchange (`star_F_BT` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem star_T_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T F (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) (tri (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) w)) (tri (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) (tri (tri T B (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) w)) :=
  (star_F_BT tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the clause at the frame `[T x T⁵]`, front `F`, pivot `T`: the conjugation of the exchange (`star_F_BF` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem star_T_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T F (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) w)) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) w)) :=
  (star_F_BF tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the clause at the frame `[T x T⁵]`, front `B`, pivot `F`: the conjugation of the exchange (`star_F_BT` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem star_T_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T B (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) (tri (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) w)) (tri (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) (tri (tri T F (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) w)) :=
  (star_F_BT tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the clause at the frame `[T x T⁵]`, front `B`, pivot `T`: the conjugation of the exchange (`star_F_BF` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem star_T_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T B (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) w)) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) w)) :=
  (star_F_BF tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the clause at the frame `[T x T⁵]`, front `T`, pivot `F`: the conjugation of the exchange (`star_F_FB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem star_T_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) (tri (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) w)) (tri (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) (tri (tri T F (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) w)) :=
  (star_F_FB tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the clause at the frame `[T x T⁵]`, front `T`, pivot `B`: the conjugation of the exchange (`star_F_FB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem star_T_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T T (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) (tri (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) w)) (tri (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) (tri (tri T B (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) w)) :=
  (star_F_FB tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the clause at the frame `[F [F x F⁵] F⁵]`, front `F`, pivot `B`: the conjugation of `star_F_FB` -/
theorem star_FF_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F (tri F F (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F B (tri F F (tri F F F))) (tri F F (tri F F F))) (tri (tri F (tri F B (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F B (tri F F (tri F F F))) (tri F F (tri F F F))) w)) (tri (tri F (tri F B (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F B (tri F F (tri F F F))) (tri F F (tri F F F))) (tri (tri F (tri F B (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F T (tri F F (tri F F F))) (tri F F (tri F F F))) w)) :=
  Spine.Frames.frame_conj carry pullF pullB meet nest (star_F_FB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (Spine.Frames.central_tri carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Spine.Frames.central_tri carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F))))))))))) (Spine.Frames.central_tri carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (cen_F_T tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Spine.Frames.central_tri carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F))))))))))) w

/-- the clause at the frame `[F [F x F⁵] F⁵]`, front `F`, pivot `T`: the conjugation of `star_F_FT` (`star_FF_FB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem star_FF_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F (tri F F (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F T (tri F F (tri F F F))) (tri F F (tri F F F))) (tri (tri F (tri F T (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F T (tri F F (tri F F F))) (tri F F (tri F F F))) w)) (tri (tri F (tri F T (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F T (tri F F (tri F F F))) (tri F F (tri F F F))) (tri (tri F (tri F T (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F B (tri F F (tri F F F))) (tri F F (tri F F F))) w)) :=
  (star_FF_FB tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the clause at the frame `[F [F x F⁵] F⁵]`, front `B`, pivot `F`: the conjugation of `star_F_BF` -/
theorem star_FF_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F (tri F B (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F F (tri F F (tri F F F))) (tri F F (tri F F F))) (tri (tri F (tri F F (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F F (tri F F (tri F F F))) (tri F F (tri F F F))) w)) (tri (tri F (tri F F (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F F (tri F F (tri F F F))) (tri F F (tri F F F))) (tri (tri F (tri F F (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F T (tri F F (tri F F F))) (tri F F (tri F F F))) w)) :=
  Spine.Frames.frame_conj carry pullF pullB meet nest (star_F_BF tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (Spine.Frames.central_tri carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Spine.Frames.central_tri carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Spine.Frames.central_tri carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F))))))))))) (Spine.Frames.central_tri carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (cen_F_T tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Spine.Frames.central_tri carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F))))))))))) w

/-- the clause at the frame `[F [F x F⁵] F⁵]`, front `B`, pivot `T`: the conjugation of `star_F_BT` -/
theorem star_FF_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F (tri F B (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F T (tri F F (tri F F F))) (tri F F (tri F F F))) (tri (tri F (tri F T (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F T (tri F F (tri F F F))) (tri F F (tri F F F))) w)) (tri (tri F (tri F T (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F T (tri F F (tri F F F))) (tri F F (tri F F F))) (tri (tri F (tri F T (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F F (tri F F (tri F F F))) (tri F F (tri F F F))) w)) :=
  Spine.Frames.frame_conj carry pullF pullB meet nest (star_F_BT tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (Spine.Frames.central_tri carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (cen_F_T tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Spine.Frames.central_tri carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F))))))))))) (Spine.Frames.central_tri carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Spine.Frames.central_tri carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Spine.Frames.central_tri carry pullF pullB meet nest (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F))))))))))) w

/-- the clause at the frame `[F [F x F⁵] F⁵]`, front `T`, pivot `F`: the conjugation of `star_F_TF` (`star_FF_BF` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem star_FF_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F (tri F T (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F F (tri F F (tri F F F))) (tri F F (tri F F F))) (tri (tri F (tri F F (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F F (tri F F (tri F F F))) (tri F F (tri F F F))) w)) (tri (tri F (tri F F (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F F (tri F F (tri F F F))) (tri F F (tri F F F))) (tri (tri F (tri F F (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F B (tri F F (tri F F F))) (tri F F (tri F F F))) w)) :=
  (star_FF_BF tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the clause at the frame `[F [F x F⁵] F⁵]`, front `T`, pivot `B`: the conjugation of `star_F_TB` (`star_FF_BT` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem star_FF_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F (tri F T (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F B (tri F F (tri F F F))) (tri F F (tri F F F))) (tri (tri F (tri F B (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F B (tri F F (tri F F F))) (tri F F (tri F F F))) w)) (tri (tri F (tri F B (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F B (tri F F (tri F F F))) (tri F F (tri F F F))) (tri (tri F (tri F B (tri F F (tri F F F))) (tri F F (tri F F F))) (tri F (tri F F (tri F F (tri F F F))) (tri F F (tri F F F))) w)) :=
  (star_FF_BT tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the clause at the frame `[F [B x B⁵] F⁵]`, front `F`, pivot `B`: the conjugation of `star_B_FB` -/
theorem star_FB_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F (tri B F (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B B (tri B B (tri B B B))) (tri F F (tri F F F))) (tri (tri F (tri B B (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B B (tri B B (tri B B B))) (tri F F (tri F F F))) w)) (tri (tri F (tri B B (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B B (tri B B (tri B B B))) (tri F F (tri F F F))) (tri (tri F (tri B B (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B T (tri B B (tri B B B))) (tri F F (tri F F F))) w)) :=
  Spine.Frames.frame_conj carry pullF pullB meet nest (star_B_FB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_T tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))) w

/-- the clause at the frame `[F [B x B⁵] F⁵]`, front `F`, pivot `T`: the conjugation of `star_B_FT` -/
theorem star_FB_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F (tri B F (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B T (tri B B (tri B B B))) (tri F F (tri F F F))) (tri (tri F (tri B T (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B T (tri B B (tri B B B))) (tri F F (tri F F F))) w)) (tri (tri F (tri B T (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B T (tri B B (tri B B B))) (tri F F (tri F F F))) (tri (tri F (tri B T (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B B (tri B B (tri B B B))) (tri F F (tri F F F))) w)) :=
  Spine.Frames.frame_conj carry pullF pullB meet nest (star_B_FT tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_T tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))) w

/-- the clause at the frame `[F [B x B⁵] F⁵]`, front `B`, pivot `F`: the conjugation of `star_B_BF` -/
theorem star_FB_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F (tri B B (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B F (tri B B (tri B B B))) (tri F F (tri F F F))) (tri (tri F (tri B F (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B F (tri B B (tri B B B))) (tri F F (tri F F F))) w)) (tri (tri F (tri B F (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B F (tri B B (tri B B B))) (tri F F (tri F F F))) (tri (tri F (tri B F (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B T (tri B B (tri B B B))) (tri F F (tri F F F))) w)) :=
  Spine.Frames.frame_conj carry pullF pullB meet nest (star_B_BF tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_T tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))) w

/-- the clause at the frame `[F [B x B⁵] F⁵]`, front `B`, pivot `T`: the conjugation of `star_B_BT` -/
theorem star_FB_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F (tri B B (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B T (tri B B (tri B B B))) (tri F F (tri F F F))) (tri (tri F (tri B T (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B T (tri B B (tri B B B))) (tri F F (tri F F F))) w)) (tri (tri F (tri B T (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B T (tri B B (tri B B B))) (tri F F (tri F F F))) (tri (tri F (tri B T (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B F (tri B B (tri B B B))) (tri F F (tri F F F))) w)) :=
  Spine.Frames.frame_conj carry pullF pullB meet nest (star_B_BT tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_T tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))) w

/-- the clause at the frame `[F [B x B⁵] F⁵]`, front `T`, pivot `F`: the conjugation of `star_B_TF` -/
theorem star_FB_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F (tri B T (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B F (tri B B (tri B B B))) (tri F F (tri F F F))) (tri (tri F (tri B F (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B F (tri B B (tri B B B))) (tri F F (tri F F F))) w)) (tri (tri F (tri B F (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B F (tri B B (tri B B B))) (tri F F (tri F F F))) (tri (tri F (tri B F (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B B (tri B B (tri B B B))) (tri F F (tri F F F))) w)) :=
  Spine.Frames.frame_conj carry pullF pullB meet nest (star_B_TF tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))) w

/-- the clause at the frame `[F [B x B⁵] F⁵]`, front `T`, pivot `B`: the conjugation of `star_B_TB` -/
theorem star_FB_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F (tri B T (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B B (tri B B (tri B B B))) (tri F F (tri F F F))) (tri (tri F (tri B B (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B B (tri B B (tri B B B))) (tri F F (tri F F F))) w)) (tri (tri F (tri B B (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B B (tri B B (tri B B B))) (tri F F (tri F F F))) (tri (tri F (tri B B (tri B B (tri B B B))) (tri F F (tri F F F))) (tri F (tri B F (tri B B (tri B B B))) (tri F F (tri F F F))) w)) :=
  Spine.Frames.frame_conj carry pullF pullB meet nest (star_B_TB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F (tri F F F) F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri F F F) F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F F F) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.refl meet nest pullF (tri F F F)))))))) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (Spine.Frames.central_tri carry pullF pullB meet nest (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (cen_F_B tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))) w

/-- the clause at the frame `[F [T x T⁵] F⁵]`, front `F`, pivot `B`: the conjugation of `star_T_FB` (`star_FB_FT` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem star_FT_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F (tri T F (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T B (tri T T (tri T T T))) (tri F F (tri F F F))) (tri (tri F (tri T B (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T B (tri T T (tri T T T))) (tri F F (tri F F F))) w)) (tri (tri F (tri T B (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T B (tri T T (tri T T T))) (tri F F (tri F F F))) (tri (tri F (tri T B (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T T (tri T T (tri T T T))) (tri F F (tri F F F))) w)) :=
  (star_FB_FT tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the clause at the frame `[F [T x T⁵] F⁵]`, front `F`, pivot `T`: the conjugation of `star_T_FT` (`star_FB_FB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem star_FT_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F (tri T F (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T T (tri T T (tri T T T))) (tri F F (tri F F F))) (tri (tri F (tri T T (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T T (tri T T (tri T T T))) (tri F F (tri F F F))) w)) (tri (tri F (tri T T (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T T (tri T T (tri T T T))) (tri F F (tri F F F))) (tri (tri F (tri T T (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T B (tri T T (tri T T T))) (tri F F (tri F F F))) w)) :=
  (star_FB_FB tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the clause at the frame `[F [T x T⁵] F⁵]`, front `B`, pivot `F`: the conjugation of `star_T_BF` (`star_FB_TF` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem star_FT_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F (tri T B (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T F (tri T T (tri T T T))) (tri F F (tri F F F))) (tri (tri F (tri T F (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T F (tri T T (tri T T T))) (tri F F (tri F F F))) w)) (tri (tri F (tri T F (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T F (tri T T (tri T T T))) (tri F F (tri F F F))) (tri (tri F (tri T F (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T T (tri T T (tri T T T))) (tri F F (tri F F F))) w)) :=
  (star_FB_TF tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the clause at the frame `[F [T x T⁵] F⁵]`, front `B`, pivot `T`: the conjugation of `star_T_BT` (`star_FB_TB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem star_FT_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F (tri T B (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T T (tri T T (tri T T T))) (tri F F (tri F F F))) (tri (tri F (tri T T (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T T (tri T T (tri T T T))) (tri F F (tri F F F))) w)) (tri (tri F (tri T T (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T T (tri T T (tri T T T))) (tri F F (tri F F F))) (tri (tri F (tri T T (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T F (tri T T (tri T T T))) (tri F F (tri F F F))) w)) :=
  (star_FB_TB tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the clause at the frame `[F [T x T⁵] F⁵]`, front `T`, pivot `F`: the conjugation of `star_T_TF` (`star_FB_BF` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem star_FT_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F (tri T T (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T F (tri T T (tri T T T))) (tri F F (tri F F F))) (tri (tri F (tri T F (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T F (tri T T (tri T T T))) (tri F F (tri F F F))) w)) (tri (tri F (tri T F (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T F (tri T T (tri T T T))) (tri F F (tri F F F))) (tri (tri F (tri T F (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T B (tri T T (tri T T T))) (tri F F (tri F F F))) w)) :=
  (star_FB_BF tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the clause at the frame `[F [T x T⁵] F⁵]`, front `T`, pivot `B`: the conjugation of `star_T_TB` (`star_FB_BT` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem star_FT_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri F (tri T T (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T B (tri T T (tri T T T))) (tri F F (tri F F F))) (tri (tri F (tri T B (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T B (tri T T (tri T T T))) (tri F F (tri F F F))) w)) (tri (tri F (tri T B (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T B (tri T T (tri T T T))) (tri F F (tri F F F))) (tri (tri F (tri T B (tri T T (tri T T T))) (tri F F (tri F F F))) (tri F (tri T F (tri T T (tri T T T))) (tri F F (tri F F F))) w)) :=
  (star_FB_BT tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the clause at the frame `[B [F x F⁵] B⁵]`, front `F`, pivot `B`: the conjugation of `star_F_FB` (`star_FB_BF` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem star_BF_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B (tri F F (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F B (tri F F (tri F F F))) (tri B B (tri B B B))) (tri (tri B (tri F B (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F B (tri F F (tri F F F))) (tri B B (tri B B B))) w)) (tri (tri B (tri F B (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F B (tri F F (tri F F F))) (tri B B (tri B B B))) (tri (tri B (tri F B (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F T (tri F F (tri F F F))) (tri B B (tri B B B))) w)) :=
  (star_FB_BF tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the clause at the frame `[B [F x F⁵] B⁵]`, front `F`, pivot `T`: the conjugation of `star_F_FT` (`star_FB_BT` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem star_BF_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B (tri F F (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F T (tri F F (tri F F F))) (tri B B (tri B B B))) (tri (tri B (tri F T (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F T (tri F F (tri F F F))) (tri B B (tri B B B))) w)) (tri (tri B (tri F T (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F T (tri F F (tri F F F))) (tri B B (tri B B B))) (tri (tri B (tri F T (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F B (tri F F (tri F F F))) (tri B B (tri B B B))) w)) :=
  (star_FB_BT tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the clause at the frame `[B [F x F⁵] B⁵]`, front `B`, pivot `F`: the conjugation of `star_F_BF` (`star_FB_FB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem star_BF_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B (tri F B (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F F (tri F F (tri F F F))) (tri B B (tri B B B))) (tri (tri B (tri F F (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F F (tri F F (tri F F F))) (tri B B (tri B B B))) w)) (tri (tri B (tri F F (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F F (tri F F (tri F F F))) (tri B B (tri B B B))) (tri (tri B (tri F F (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F T (tri F F (tri F F F))) (tri B B (tri B B B))) w)) :=
  (star_FB_FB tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the clause at the frame `[B [F x F⁵] B⁵]`, front `B`, pivot `T`: the conjugation of `star_F_BT` (`star_FB_FT` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem star_BF_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B (tri F B (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F T (tri F F (tri F F F))) (tri B B (tri B B B))) (tri (tri B (tri F T (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F T (tri F F (tri F F F))) (tri B B (tri B B B))) w)) (tri (tri B (tri F T (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F T (tri F F (tri F F F))) (tri B B (tri B B B))) (tri (tri B (tri F T (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F F (tri F F (tri F F F))) (tri B B (tri B B B))) w)) :=
  (star_FB_FT tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the clause at the frame `[B [F x F⁵] B⁵]`, front `T`, pivot `F`: the conjugation of `star_F_TF` (`star_FB_TB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem star_BF_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B (tri F T (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F F (tri F F (tri F F F))) (tri B B (tri B B B))) (tri (tri B (tri F F (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F F (tri F F (tri F F F))) (tri B B (tri B B B))) w)) (tri (tri B (tri F F (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F F (tri F F (tri F F F))) (tri B B (tri B B B))) (tri (tri B (tri F F (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F B (tri F F (tri F F F))) (tri B B (tri B B B))) w)) :=
  (star_FB_TB tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the clause at the frame `[B [F x F⁵] B⁵]`, front `T`, pivot `B`: the conjugation of `star_F_TB` (`star_FB_TF` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem star_BF_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B (tri F T (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F B (tri F F (tri F F F))) (tri B B (tri B B B))) (tri (tri B (tri F B (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F B (tri F F (tri F F F))) (tri B B (tri B B B))) w)) (tri (tri B (tri F B (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F B (tri F F (tri F F F))) (tri B B (tri B B B))) (tri (tri B (tri F B (tri F F (tri F F F))) (tri B B (tri B B B))) (tri B (tri F F (tri F F (tri F F F))) (tri B B (tri B B B))) w)) :=
  (star_FB_TF tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the clause at the frame `[B [B x B⁵] B⁵]`, front `F`, pivot `B`: the conjugation of `star_B_FB` (`star_FF_BF` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem star_BB_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B (tri B F (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B B (tri B B (tri B B B))) (tri B B (tri B B B))) (tri (tri B (tri B B (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B B (tri B B (tri B B B))) (tri B B (tri B B B))) w)) (tri (tri B (tri B B (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B B (tri B B (tri B B B))) (tri B B (tri B B B))) (tri (tri B (tri B B (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B T (tri B B (tri B B B))) (tri B B (tri B B B))) w)) :=
  (star_FF_BF tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the clause at the frame `[B [B x B⁵] B⁵]`, front `F`, pivot `T`: the conjugation of `star_B_FT` (`star_FF_BT` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem star_BB_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B (tri B F (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B T (tri B B (tri B B B))) (tri B B (tri B B B))) (tri (tri B (tri B T (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B T (tri B B (tri B B B))) (tri B B (tri B B B))) w)) (tri (tri B (tri B T (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B T (tri B B (tri B B B))) (tri B B (tri B B B))) (tri (tri B (tri B T (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B B (tri B B (tri B B B))) (tri B B (tri B B B))) w)) :=
  (star_FF_BT tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the clause at the frame `[B [B x B⁵] B⁵]`, front `B`, pivot `F`: the conjugation of `star_B_BF` (`star_FF_FB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem star_BB_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B (tri B B (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B F (tri B B (tri B B B))) (tri B B (tri B B B))) (tri (tri B (tri B F (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B F (tri B B (tri B B B))) (tri B B (tri B B B))) w)) (tri (tri B (tri B F (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B F (tri B B (tri B B B))) (tri B B (tri B B B))) (tri (tri B (tri B F (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B T (tri B B (tri B B B))) (tri B B (tri B B B))) w)) :=
  (star_FF_FB tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the clause at the frame `[B [B x B⁵] B⁵]`, front `B`, pivot `T`: the conjugation of `star_B_BT` (`star_FF_FB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem star_BB_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B (tri B B (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B T (tri B B (tri B B B))) (tri B B (tri B B B))) (tri (tri B (tri B T (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B T (tri B B (tri B B B))) (tri B B (tri B B B))) w)) (tri (tri B (tri B T (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B T (tri B B (tri B B B))) (tri B B (tri B B B))) (tri (tri B (tri B T (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B F (tri B B (tri B B B))) (tri B B (tri B B B))) w)) :=
  (star_FF_FB tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the clause at the frame `[B [B x B⁵] B⁵]`, front `T`, pivot `F`: the conjugation of `star_B_TF` (`star_FF_BT` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem star_BB_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B (tri B T (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B F (tri B B (tri B B B))) (tri B B (tri B B B))) (tri (tri B (tri B F (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B F (tri B B (tri B B B))) (tri B B (tri B B B))) w)) (tri (tri B (tri B F (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B F (tri B B (tri B B B))) (tri B B (tri B B B))) (tri (tri B (tri B F (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B B (tri B B (tri B B B))) (tri B B (tri B B B))) w)) :=
  (star_FF_BT tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the clause at the frame `[B [B x B⁵] B⁵]`, front `T`, pivot `B`: the conjugation of `star_B_TB` (`star_FF_BF` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem star_BB_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B (tri B T (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B B (tri B B (tri B B B))) (tri B B (tri B B B))) (tri (tri B (tri B B (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B B (tri B B (tri B B B))) (tri B B (tri B B B))) w)) (tri (tri B (tri B B (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B B (tri B B (tri B B B))) (tri B B (tri B B B))) (tri (tri B (tri B B (tri B B (tri B B B))) (tri B B (tri B B B))) (tri B (tri B F (tri B B (tri B B B))) (tri B B (tri B B B))) w)) :=
  (star_FF_BF tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the clause at the frame `[B [T x T⁵] B⁵]`, front `F`, pivot `B`: the conjugation of `star_T_FB` (`star_FB_TF` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem star_BT_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B (tri T F (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T B (tri T T (tri T T T))) (tri B B (tri B B B))) (tri (tri B (tri T B (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T B (tri T T (tri T T T))) (tri B B (tri B B B))) w)) (tri (tri B (tri T B (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T B (tri T T (tri T T T))) (tri B B (tri B B B))) (tri (tri B (tri T B (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T T (tri T T (tri T T T))) (tri B B (tri B B B))) w)) :=
  (star_FB_TF tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the clause at the frame `[B [T x T⁵] B⁵]`, front `F`, pivot `T`: the conjugation of `star_T_FT` (`star_FB_TB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem star_BT_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B (tri T F (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T T (tri T T (tri T T T))) (tri B B (tri B B B))) (tri (tri B (tri T T (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T T (tri T T (tri T T T))) (tri B B (tri B B B))) w)) (tri (tri B (tri T T (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T T (tri T T (tri T T T))) (tri B B (tri B B B))) (tri (tri B (tri T T (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T B (tri T T (tri T T T))) (tri B B (tri B B B))) w)) :=
  (star_FB_TB tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the clause at the frame `[B [T x T⁵] B⁵]`, front `B`, pivot `F`: the conjugation of `star_T_BF` (`star_FB_FT` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem star_BT_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B (tri T B (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T F (tri T T (tri T T T))) (tri B B (tri B B B))) (tri (tri B (tri T F (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T F (tri T T (tri T T T))) (tri B B (tri B B B))) w)) (tri (tri B (tri T F (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T F (tri T T (tri T T T))) (tri B B (tri B B B))) (tri (tri B (tri T F (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T T (tri T T (tri T T T))) (tri B B (tri B B B))) w)) :=
  (star_FB_FT tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the clause at the frame `[B [T x T⁵] B⁵]`, front `B`, pivot `T`: the conjugation of `star_T_BT` (`star_FB_FB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem star_BT_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B (tri T B (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T T (tri T T (tri T T T))) (tri B B (tri B B B))) (tri (tri B (tri T T (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T T (tri T T (tri T T T))) (tri B B (tri B B B))) w)) (tri (tri B (tri T T (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T T (tri T T (tri T T T))) (tri B B (tri B B B))) (tri (tri B (tri T T (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T F (tri T T (tri T T T))) (tri B B (tri B B B))) w)) :=
  (star_FB_FB tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the clause at the frame `[B [T x T⁵] B⁵]`, front `T`, pivot `F`: the conjugation of `star_T_TF` (`star_FB_BT` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem star_BT_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B (tri T T (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T F (tri T T (tri T T T))) (tri B B (tri B B B))) (tri (tri B (tri T F (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T F (tri T T (tri T T T))) (tri B B (tri B B B))) w)) (tri (tri B (tri T F (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T F (tri T T (tri T T T))) (tri B B (tri B B B))) (tri (tri B (tri T F (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T B (tri T T (tri T T T))) (tri B B (tri B B B))) w)) :=
  (star_FB_BT tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the clause at the frame `[B [T x T⁵] B⁵]`, front `T`, pivot `B`: the conjugation of `star_T_TB` (`star_FB_BF` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem star_BT_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri B (tri T T (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T B (tri T T (tri T T T))) (tri B B (tri B B B))) (tri (tri B (tri T B (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T B (tri T T (tri T T T))) (tri B B (tri B B B))) w)) (tri (tri B (tri T B (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T B (tri T T (tri T T T))) (tri B B (tri B B B))) (tri (tri B (tri T B (tri T T (tri T T T))) (tri B B (tri B B B))) (tri B (tri T F (tri T T (tri T T T))) (tri B B (tri B B B))) w)) :=
  (star_FB_BF tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the clause at the frame `[T [F x F⁵] T⁵]`, front `F`, pivot `B`: the conjugation of `star_F_FB` (`star_FB_BT` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem star_TF_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T (tri F F (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F B (tri F F (tri F F F))) (tri T T (tri T T T))) (tri (tri T (tri F B (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F B (tri F F (tri F F F))) (tri T T (tri T T T))) w)) (tri (tri T (tri F B (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F B (tri F F (tri F F F))) (tri T T (tri T T T))) (tri (tri T (tri F B (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F T (tri F F (tri F F F))) (tri T T (tri T T T))) w)) :=
  (star_FB_BT tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the clause at the frame `[T [F x F⁵] T⁵]`, front `F`, pivot `T`: the conjugation of `star_F_FT` (`star_FB_BF` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem star_TF_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T (tri F F (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F T (tri F F (tri F F F))) (tri T T (tri T T T))) (tri (tri T (tri F T (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F T (tri F F (tri F F F))) (tri T T (tri T T T))) w)) (tri (tri T (tri F T (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F T (tri F F (tri F F F))) (tri T T (tri T T T))) (tri (tri T (tri F T (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F B (tri F F (tri F F F))) (tri T T (tri T T T))) w)) :=
  (star_FB_BF tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the clause at the frame `[T [F x F⁵] T⁵]`, front `B`, pivot `F`: the conjugation of `star_F_BF` (`star_FB_TB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem star_TF_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T (tri F B (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F F (tri F F (tri F F F))) (tri T T (tri T T T))) (tri (tri T (tri F F (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F F (tri F F (tri F F F))) (tri T T (tri T T T))) w)) (tri (tri T (tri F F (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F F (tri F F (tri F F F))) (tri T T (tri T T T))) (tri (tri T (tri F F (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F T (tri F F (tri F F F))) (tri T T (tri T T T))) w)) :=
  (star_FB_TB tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the clause at the frame `[T [F x F⁵] T⁵]`, front `B`, pivot `T`: the conjugation of `star_F_BT` (`star_FB_TF` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem star_TF_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T (tri F B (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F T (tri F F (tri F F F))) (tri T T (tri T T T))) (tri (tri T (tri F T (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F T (tri F F (tri F F F))) (tri T T (tri T T T))) w)) (tri (tri T (tri F T (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F T (tri F F (tri F F F))) (tri T T (tri T T T))) (tri (tri T (tri F T (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F F (tri F F (tri F F F))) (tri T T (tri T T T))) w)) :=
  (star_FB_TF tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the clause at the frame `[T [F x F⁵] T⁵]`, front `T`, pivot `F`: the conjugation of `star_F_TF` (`star_FB_FB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem star_TF_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T (tri F T (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F F (tri F F (tri F F F))) (tri T T (tri T T T))) (tri (tri T (tri F F (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F F (tri F F (tri F F F))) (tri T T (tri T T T))) w)) (tri (tri T (tri F F (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F F (tri F F (tri F F F))) (tri T T (tri T T T))) (tri (tri T (tri F F (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F B (tri F F (tri F F F))) (tri T T (tri T T T))) w)) :=
  (star_FB_FB tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the clause at the frame `[T [F x F⁵] T⁵]`, front `T`, pivot `B`: the conjugation of `star_F_TB` (`star_FB_FT` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem star_TF_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T (tri F T (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F B (tri F F (tri F F F))) (tri T T (tri T T T))) (tri (tri T (tri F B (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F B (tri F F (tri F F F))) (tri T T (tri T T T))) w)) (tri (tri T (tri F B (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F B (tri F F (tri F F F))) (tri T T (tri T T T))) (tri (tri T (tri F B (tri F F (tri F F F))) (tri T T (tri T T T))) (tri T (tri F F (tri F F (tri F F F))) (tri T T (tri T T T))) w)) :=
  (star_FB_FT tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the clause at the frame `[T [B x B⁵] T⁵]`, front `F`, pivot `B`: the conjugation of `star_B_FB` (`star_FB_TB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem star_TB_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T (tri B F (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B B (tri B B (tri B B B))) (tri T T (tri T T T))) (tri (tri T (tri B B (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B B (tri B B (tri B B B))) (tri T T (tri T T T))) w)) (tri (tri T (tri B B (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B B (tri B B (tri B B B))) (tri T T (tri T T T))) (tri (tri T (tri B B (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B T (tri B B (tri B B B))) (tri T T (tri T T T))) w)) :=
  (star_FB_TB tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the clause at the frame `[T [B x B⁵] T⁵]`, front `F`, pivot `T`: the conjugation of `star_B_FT` (`star_FB_TF` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem star_TB_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T (tri B F (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B T (tri B B (tri B B B))) (tri T T (tri T T T))) (tri (tri T (tri B T (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B T (tri B B (tri B B B))) (tri T T (tri T T T))) w)) (tri (tri T (tri B T (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B T (tri B B (tri B B B))) (tri T T (tri T T T))) (tri (tri T (tri B T (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B B (tri B B (tri B B B))) (tri T T (tri T T T))) w)) :=
  (star_FB_TF tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the clause at the frame `[T [B x B⁵] T⁵]`, front `B`, pivot `F`: the conjugation of `star_B_BF` (`star_FB_BT` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem star_TB_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T (tri B B (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B F (tri B B (tri B B B))) (tri T T (tri T T T))) (tri (tri T (tri B F (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B F (tri B B (tri B B B))) (tri T T (tri T T T))) w)) (tri (tri T (tri B F (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B F (tri B B (tri B B B))) (tri T T (tri T T T))) (tri (tri T (tri B F (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B T (tri B B (tri B B B))) (tri T T (tri T T T))) w)) :=
  (star_FB_BT tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the clause at the frame `[T [B x B⁵] T⁵]`, front `B`, pivot `T`: the conjugation of `star_B_BT` (`star_FB_BF` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem star_TB_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T (tri B B (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B T (tri B B (tri B B B))) (tri T T (tri T T T))) (tri (tri T (tri B T (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B T (tri B B (tri B B B))) (tri T T (tri T T T))) w)) (tri (tri T (tri B T (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B T (tri B B (tri B B B))) (tri T T (tri T T T))) (tri (tri T (tri B T (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B F (tri B B (tri B B B))) (tri T T (tri T T T))) w)) :=
  (star_FB_BF tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the clause at the frame `[T [B x B⁵] T⁵]`, front `T`, pivot `F`: the conjugation of `star_B_TF` (`star_FB_FT` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem star_TB_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T (tri B T (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B F (tri B B (tri B B B))) (tri T T (tri T T T))) (tri (tri T (tri B F (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B F (tri B B (tri B B B))) (tri T T (tri T T T))) w)) (tri (tri T (tri B F (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B F (tri B B (tri B B B))) (tri T T (tri T T T))) (tri (tri T (tri B F (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B B (tri B B (tri B B B))) (tri T T (tri T T T))) w)) :=
  (star_FB_FT tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the clause at the frame `[T [B x B⁵] T⁵]`, front `T`, pivot `B`: the conjugation of `star_B_TB` (`star_FB_FB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem star_TB_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T (tri B T (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B B (tri B B (tri B B B))) (tri T T (tri T T T))) (tri (tri T (tri B B (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B B (tri B B (tri B B B))) (tri T T (tri T T T))) w)) (tri (tri T (tri B B (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B B (tri B B (tri B B B))) (tri T T (tri T T T))) (tri (tri T (tri B B (tri B B (tri B B B))) (tri T T (tri T T T))) (tri T (tri B F (tri B B (tri B B B))) (tri T T (tri T T T))) w)) :=
  (star_FB_FB tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the clause at the frame `[T [T x T⁵] T⁵]`, front `F`, pivot `B`: the conjugation of `star_T_FB` (`star_FF_BT` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem star_TT_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T (tri T F (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T B (tri T T (tri T T T))) (tri T T (tri T T T))) (tri (tri T (tri T B (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T B (tri T T (tri T T T))) (tri T T (tri T T T))) w)) (tri (tri T (tri T B (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T B (tri T T (tri T T T))) (tri T T (tri T T T))) (tri (tri T (tri T B (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T T (tri T T (tri T T T))) (tri T T (tri T T T))) w)) :=
  (star_FF_BT tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the clause at the frame `[T [T x T⁵] T⁵]`, front `F`, pivot `T`: the conjugation of `star_T_FT` (`star_FF_BF` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem star_TT_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T (tri T F (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T T (tri T T (tri T T T))) (tri T T (tri T T T))) (tri (tri T (tri T T (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T T (tri T T (tri T T T))) (tri T T (tri T T T))) w)) (tri (tri T (tri T T (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T T (tri T T (tri T T T))) (tri T T (tri T T T))) (tri (tri T (tri T T (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T B (tri T T (tri T T T))) (tri T T (tri T T T))) w)) :=
  (star_FF_BF tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the clause at the frame `[T [T x T⁵] T⁵]`, front `B`, pivot `F`: the conjugation of `star_T_BF` (`star_FF_BT` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem star_TT_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T (tri T B (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T F (tri T T (tri T T T))) (tri T T (tri T T T))) (tri (tri T (tri T F (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T F (tri T T (tri T T T))) (tri T T (tri T T T))) w)) (tri (tri T (tri T F (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T F (tri T T (tri T T T))) (tri T T (tri T T T))) (tri (tri T (tri T F (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T T (tri T T (tri T T T))) (tri T T (tri T T T))) w)) :=
  (star_FF_BT tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the clause at the frame `[T [T x T⁵] T⁵]`, front `B`, pivot `T`: the conjugation of `star_T_BT` (`star_FF_BF` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem star_TT_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T (tri T B (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T T (tri T T (tri T T T))) (tri T T (tri T T T))) (tri (tri T (tri T T (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T T (tri T T (tri T T T))) (tri T T (tri T T T))) w)) (tri (tri T (tri T T (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T T (tri T T (tri T T T))) (tri T T (tri T T T))) (tri (tri T (tri T T (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T F (tri T T (tri T T T))) (tri T T (tri T T T))) w)) :=
  (star_FF_BF tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the clause at the frame `[T [T x T⁵] T⁵]`, front `T`, pivot `F`: the conjugation of `star_T_TF` (`star_FF_FB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem star_TT_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T (tri T T (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T F (tri T T (tri T T T))) (tri T T (tri T T T))) (tri (tri T (tri T F (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T F (tri T T (tri T T T))) (tri T T (tri T T T))) w)) (tri (tri T (tri T F (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T F (tri T T (tri T T T))) (tri T T (tri T T T))) (tri (tri T (tri T F (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T B (tri T T (tri T T T))) (tri T T (tri T T T))) w)) :=
  (star_FF_FB tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the clause at the frame `[T [T x T⁵] T⁵]`, front `T`, pivot `B`: the conjugation of `star_T_TB` (`star_FF_FB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem star_TT_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri T (tri T T (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T B (tri T T (tri T T T))) (tri T T (tri T T T))) (tri (tri T (tri T B (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T B (tri T T (tri T T T))) (tri T T (tri T T T))) w)) (tri (tri T (tri T B (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T B (tri T T (tri T T T))) (tri T T (tri T T T))) (tri (tri T (tri T B (tri T T (tri T T T))) (tri T T (tri T T T))) (tri T (tri T F (tri T T (tri T T T))) (tri T T (tri T T T))) w)) :=
  (star_FF_FB tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the level 5 clause, front `F`, pivot `B`, read at the frame of the level 7 -/
theorem lvl5at7_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))))) (tri (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))))) w)) (tri (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))))) (tri (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))))) w)) :=
  lvl5_FB tri (tri F F (tri F F (tri F F F))) (tri B B (tri B B (tri B B B))) (tri T T (tri T T (tri T T T))) K carry pullF pullB (lvl7_BT tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri T T (tri T T (tri T T T)))) (lvl7_FT tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri T T (tri T T (tri T T T)))) (lvl7_TF tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F F (tri F F (tri F F F)))) (lvl7_BF tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F F (tri F F (tri F F F)))) (lvl7_TB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri B B (tri B B (tri B B B)))) (lvl7_FB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri B B (tri B B (tri B B B)))) meet nest w

/-- the level 5 clause, front `F`, pivot `T`, read at the frame of the level 7 (`lvl5at7_FB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem lvl5at7_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))))) (tri (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))))) w)) (tri (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))))) (tri (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))))) w)) :=
  (lvl5at7_FB tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the level 5 clause, front `B`, pivot `F`, read at the frame of the level 7 (`lvl5at7_FB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem lvl5at7_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))))) (tri (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))))) w)) (tri (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))))) (tri (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))))) w)) :=
  (lvl5at7_FB tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the level 5 clause, front `B`, pivot `T`, read at the frame of the level 7 (`lvl5at7_FB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem lvl5at7_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))))) (tri (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))))) w)) (tri (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))))) (tri (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))))) w)) :=
  (lvl5at7_FB tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the level 5 clause, front `T`, pivot `F`, read at the frame of the level 7 (`lvl5at7_FB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem lvl5at7_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))))) (tri (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))))) w)) (tri (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))))) (tri (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))))) w)) :=
  (lvl5at7_FB tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the level 5 clause, front `T`, pivot `B`, read at the frame of the level 7 (`lvl5at7_FB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem lvl5at7_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))))) (tri (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))))) w)) (tri (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))))) (tri (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))))) w)) :=
  (lvl5at7_FB tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the cube clause, front `F`, pivot `B`, read at the frame `[F x F⁵]` -/
theorem lvl3atF_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F)))) (tri (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F)))) (tri (tri (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F)))) (tri (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F)))) w)) (tri (tri (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F)))) (tri (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F)))) (tri (tri (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F)))) (tri (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F)))) w)) :=
  lvl3_FB tri (tri F F (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) K carry pullF pullB (star_F_BT tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F T (tri F F (tri F F F)))) (star_F_FT tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F T (tri F F (tri F F F)))) (star_F_TF tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F F (tri F F (tri F F F)))) (star_F_BF tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F F (tri F F (tri F F F)))) (star_F_TB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F B (tri F F (tri F F F)))) (star_F_FB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F B (tri F F (tri F F F)))) meet nest w

/-- the cube clause, front `F`, pivot `T`, read at the frame `[F x F⁵]` (`lvl3atF_FB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem lvl3atF_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F)))) (tri (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F)))) (tri (tri (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F)))) (tri (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F)))) w)) (tri (tri (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F)))) (tri (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F)))) (tri (tri (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F)))) (tri (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F)))) w)) :=
  (lvl3atF_FB tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the cube clause, front `B`, pivot `F`, read at the frame `[F x F⁵]` -/
theorem lvl3atF_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F)))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F)))) (tri (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F)))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F)))) w)) (tri (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F)))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F)))) (tri (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F)))) (tri (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F)))) w)) :=
  lvl3_BF tri (tri F F (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) K carry pullF pullB (star_F_BT tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F T (tri F F (tri F F F)))) (star_F_FT tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F T (tri F F (tri F F F)))) (star_F_TF tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F F (tri F F (tri F F F)))) (star_F_BF tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F F (tri F F (tri F F F)))) (star_F_TB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F B (tri F F (tri F F F)))) (star_F_FB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F B (tri F F (tri F F F)))) meet nest w

/-- the cube clause, front `B`, pivot `T`, read at the frame `[F x F⁵]` -/
theorem lvl3atF_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F)))) (tri (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F)))) (tri (tri (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F)))) (tri (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F)))) w)) (tri (tri (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F)))) (tri (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F)))) (tri (tri (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F)))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F)))) w)) :=
  lvl3_BT tri (tri F F (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) K carry pullF pullB (star_F_BT tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F T (tri F F (tri F F F)))) (star_F_FT tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F T (tri F F (tri F F F)))) (star_F_TF tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F F (tri F F (tri F F F)))) (star_F_BF tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F F (tri F F (tri F F F)))) (star_F_TB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F B (tri F F (tri F F F)))) (star_F_FB tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F B (tri F F (tri F F F)))) meet nest w

/-- the cube clause, front `T`, pivot `F`, read at the frame `[F x F⁵]` (`lvl3atF_BF` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem lvl3atF_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F)))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F)))) (tri (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F)))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F)))) w)) (tri (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F)))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F)))) (tri (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F)))) (tri (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F)))) w)) :=
  (lvl3atF_BF tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the cube clause, front `T`, pivot `B`, read at the frame `[F x F⁵]` (`lvl3atF_BT` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem lvl3atF_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F))) (tri F T (tri F F (tri F F F)))) (tri (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F)))) (tri (tri (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F)))) (tri (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F)))) w)) (tri (tri (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F)))) (tri (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F)))) (tri (tri (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F))) (tri F B (tri F F (tri F F F)))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F)))) w)) :=
  (lvl3atF_BT tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the cube clause, front `F`, pivot `B`, read at the frame `[B x B⁵]` (`lvl3atF_BF` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem lvl3atB_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B)))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B)))) (tri (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B)))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B)))) w)) (tri (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B)))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B)))) (tri (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B)))) (tri (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B)))) w)) :=
  (lvl3atF_BF tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the cube clause, front `F`, pivot `T`, read at the frame `[B x B⁵]` (`lvl3atF_BT` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem lvl3atB_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B)))) (tri (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B)))) (tri (tri (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B)))) (tri (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B)))) w)) (tri (tri (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B)))) (tri (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B)))) (tri (tri (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B)))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B)))) w)) :=
  (lvl3atF_BT tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the cube clause, front `B`, pivot `F`, read at the frame `[B x B⁵]` (`lvl3atF_FB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem lvl3atB_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B)))) (tri (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B)))) (tri (tri (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B)))) (tri (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B)))) w)) (tri (tri (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B)))) (tri (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B)))) (tri (tri (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B)))) (tri (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B)))) w)) :=
  (lvl3atF_FB tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the cube clause, front `B`, pivot `T`, read at the frame `[B x B⁵]` (`lvl3atF_FB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem lvl3atB_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B)))) (tri (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B)))) (tri (tri (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B)))) (tri (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B)))) w)) (tri (tri (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B)))) (tri (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B)))) (tri (tri (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B)))) (tri (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B)))) w)) :=
  (lvl3atF_FB tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the cube clause, front `T`, pivot `F`, read at the frame `[B x B⁵]` (`lvl3atF_BT` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem lvl3atB_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B)))) (tri (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B)))) (tri (tri (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B)))) (tri (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B)))) w)) (tri (tri (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B)))) (tri (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B)))) (tri (tri (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B)))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B)))) w)) :=
  (lvl3atF_BT tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the cube clause, front `T`, pivot `B`, read at the frame `[B x B⁵]` (`lvl3atF_BF` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem lvl3atB_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B))) (tri B T (tri B B (tri B B B)))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B)))) (tri (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B)))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B)))) w)) (tri (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B)))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B)))) (tri (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B)))) (tri (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B))) (tri B F (tri B B (tri B B B)))) w)) :=
  (lvl3atF_BF tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the cube clause, front `F`, pivot `B`, read at the frame `[T x T⁵]` (`lvl3atF_BT` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem lvl3atT_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T)))) (tri (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T)))) (tri (tri (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T)))) (tri (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T)))) w)) (tri (tri (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T)))) (tri (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T)))) (tri (tri (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T)))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T)))) w)) :=
  (lvl3atF_BT tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the cube clause, front `F`, pivot `T`, read at the frame `[T x T⁵]` (`lvl3atF_BF` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem lvl3atT_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T)))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T)))) (tri (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T)))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T)))) w)) (tri (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T)))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T)))) (tri (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T)))) (tri (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T)))) w)) :=
  (lvl3atF_BF tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the cube clause, front `B`, pivot `F`, read at the frame `[T x T⁵]` (`lvl3atF_BT` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem lvl3atT_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T)))) (tri (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T)))) (tri (tri (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T)))) (tri (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T)))) w)) (tri (tri (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T)))) (tri (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T)))) (tri (tri (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T)))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T)))) w)) :=
  (lvl3atF_BT tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the cube clause, front `B`, pivot `T`, read at the frame `[T x T⁵]` (`lvl3atF_BF` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem lvl3atT_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T)))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T)))) (tri (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T)))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T)))) w)) (tri (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T)))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T)))) (tri (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T)))) (tri (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T)))) w)) :=
  (lvl3atF_BF tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the cube clause, front `T`, pivot `F`, read at the frame `[T x T⁵]` (`lvl3atF_FB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem lvl3atT_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T)))) (tri (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T)))) (tri (tri (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T)))) (tri (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T)))) w)) (tri (tri (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T)))) (tri (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T)))) (tri (tri (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T)))) (tri (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T)))) w)) :=
  (lvl3atF_FB tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the cube clause, front `T`, pivot `B`, read at the frame `[T x T⁵]` (`lvl3atF_FB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem lvl3atT_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T)))) (tri (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T)))) (tri (tri (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T)))) (tri (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T)))) w)) (tri (tri (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T)))) (tri (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T)))) (tri (tri (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T))) (tri T B (tri T T (tri T T T)))) (tri (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T))) (tri T F (tri T T (tri T T T)))) w)) :=
  (lvl3atF_FB tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

end LevelsFrame
end Tristar3

#print axioms Tristar3.LevelsFrame.lvl3_FB
#print axioms Tristar3.LevelsFrame.lvl3_FT
#print axioms Tristar3.LevelsFrame.lvl3_BF
#print axioms Tristar3.LevelsFrame.lvl3_BT
#print axioms Tristar3.LevelsFrame.lvl3_TF
#print axioms Tristar3.LevelsFrame.lvl3_TB
#print axioms Tristar3.LevelsFrame.lvl5_FB
#print axioms Tristar3.LevelsFrame.lvl5_FT
#print axioms Tristar3.LevelsFrame.lvl5_BF
#print axioms Tristar3.LevelsFrame.lvl5_BT
#print axioms Tristar3.LevelsFrame.lvl5_TF
#print axioms Tristar3.LevelsFrame.lvl5_TB
#print axioms Tristar3.LevelsFrame.lvl7_FB
#print axioms Tristar3.LevelsFrame.lvl7_FT
#print axioms Tristar3.LevelsFrame.lvl7_BF
#print axioms Tristar3.LevelsFrame.lvl7_BT
#print axioms Tristar3.LevelsFrame.lvl7_TF
#print axioms Tristar3.LevelsFrame.lvl7_TB
#print axioms Tristar3.LevelsFrame.lvl9_FB
#print axioms Tristar3.LevelsFrame.lvl9_FT
#print axioms Tristar3.LevelsFrame.lvl9_BF
#print axioms Tristar3.LevelsFrame.lvl9_BT
#print axioms Tristar3.LevelsFrame.lvl9_TF
#print axioms Tristar3.LevelsFrame.lvl9_TB
#print axioms Tristar3.LevelsFrame.lvl11_FB
#print axioms Tristar3.LevelsFrame.lvl11_FT
#print axioms Tristar3.LevelsFrame.lvl11_BF
#print axioms Tristar3.LevelsFrame.lvl11_BT
#print axioms Tristar3.LevelsFrame.lvl11_TF
#print axioms Tristar3.LevelsFrame.lvl11_TB
#print axioms Tristar3.LevelsFrame.lvl13_FB
#print axioms Tristar3.LevelsFrame.lvl13_FT
#print axioms Tristar3.LevelsFrame.lvl13_BF
#print axioms Tristar3.LevelsFrame.lvl13_BT
#print axioms Tristar3.LevelsFrame.lvl13_TF
#print axioms Tristar3.LevelsFrame.lvl13_TB
#print axioms Tristar3.LevelsFrame.lvl15_FB
#print axioms Tristar3.LevelsFrame.lvl15_FT
#print axioms Tristar3.LevelsFrame.lvl15_BF
#print axioms Tristar3.LevelsFrame.lvl15_BT
#print axioms Tristar3.LevelsFrame.lvl15_TF
#print axioms Tristar3.LevelsFrame.lvl15_TB
#print axioms Tristar3.LevelsFrame.lvl17_FB
#print axioms Tristar3.LevelsFrame.lvl17_FT
#print axioms Tristar3.LevelsFrame.lvl17_BF
#print axioms Tristar3.LevelsFrame.lvl17_BT
#print axioms Tristar3.LevelsFrame.lvl17_TF
#print axioms Tristar3.LevelsFrame.lvl17_TB
#print axioms Tristar3.LevelsFrame.lvl19_FB
#print axioms Tristar3.LevelsFrame.lvl19_FT
#print axioms Tristar3.LevelsFrame.lvl19_BF
#print axioms Tristar3.LevelsFrame.lvl19_BT
#print axioms Tristar3.LevelsFrame.lvl19_TF
#print axioms Tristar3.LevelsFrame.lvl19_TB
#print axioms Tristar3.LevelsFrame.lvl21_FB
#print axioms Tristar3.LevelsFrame.lvl21_FT
#print axioms Tristar3.LevelsFrame.lvl21_BF
#print axioms Tristar3.LevelsFrame.lvl21_BT
#print axioms Tristar3.LevelsFrame.lvl21_TF
#print axioms Tristar3.LevelsFrame.lvl21_TB
#print axioms Tristar3.LevelsFrame.cen_F_B
#print axioms Tristar3.LevelsFrame.cen_F_T
#print axioms Tristar3.LevelsFrame.cen_B_F
#print axioms Tristar3.LevelsFrame.cen_B_T
#print axioms Tristar3.LevelsFrame.cen_T_F
#print axioms Tristar3.LevelsFrame.cen_T_B
#print axioms Tristar3.LevelsFrame.star_F_FB
#print axioms Tristar3.LevelsFrame.star_F_FT
#print axioms Tristar3.LevelsFrame.star_F_BF
#print axioms Tristar3.LevelsFrame.star_F_BT
#print axioms Tristar3.LevelsFrame.star_F_TF
#print axioms Tristar3.LevelsFrame.star_F_TB
#print axioms Tristar3.LevelsFrame.star_B_FB
#print axioms Tristar3.LevelsFrame.star_B_FT
#print axioms Tristar3.LevelsFrame.star_B_BF
#print axioms Tristar3.LevelsFrame.star_B_BT
#print axioms Tristar3.LevelsFrame.star_B_TF
#print axioms Tristar3.LevelsFrame.star_B_TB
#print axioms Tristar3.LevelsFrame.star_T_FB
#print axioms Tristar3.LevelsFrame.star_T_FT
#print axioms Tristar3.LevelsFrame.star_T_BF
#print axioms Tristar3.LevelsFrame.star_T_BT
#print axioms Tristar3.LevelsFrame.star_T_TF
#print axioms Tristar3.LevelsFrame.star_T_TB
#print axioms Tristar3.LevelsFrame.star_FF_FB
#print axioms Tristar3.LevelsFrame.star_FF_FT
#print axioms Tristar3.LevelsFrame.star_FF_BF
#print axioms Tristar3.LevelsFrame.star_FF_BT
#print axioms Tristar3.LevelsFrame.star_FF_TF
#print axioms Tristar3.LevelsFrame.star_FF_TB
#print axioms Tristar3.LevelsFrame.star_FB_FB
#print axioms Tristar3.LevelsFrame.star_FB_FT
#print axioms Tristar3.LevelsFrame.star_FB_BF
#print axioms Tristar3.LevelsFrame.star_FB_BT
#print axioms Tristar3.LevelsFrame.star_FB_TF
#print axioms Tristar3.LevelsFrame.star_FB_TB
#print axioms Tristar3.LevelsFrame.star_FT_FB
#print axioms Tristar3.LevelsFrame.star_FT_FT
#print axioms Tristar3.LevelsFrame.star_FT_BF
#print axioms Tristar3.LevelsFrame.star_FT_BT
#print axioms Tristar3.LevelsFrame.star_FT_TF
#print axioms Tristar3.LevelsFrame.star_FT_TB
#print axioms Tristar3.LevelsFrame.star_BF_FB
#print axioms Tristar3.LevelsFrame.star_BF_FT
#print axioms Tristar3.LevelsFrame.star_BF_BF
#print axioms Tristar3.LevelsFrame.star_BF_BT
#print axioms Tristar3.LevelsFrame.star_BF_TF
#print axioms Tristar3.LevelsFrame.star_BF_TB
#print axioms Tristar3.LevelsFrame.star_BB_FB
#print axioms Tristar3.LevelsFrame.star_BB_FT
#print axioms Tristar3.LevelsFrame.star_BB_BF
#print axioms Tristar3.LevelsFrame.star_BB_BT
#print axioms Tristar3.LevelsFrame.star_BB_TF
#print axioms Tristar3.LevelsFrame.star_BB_TB
#print axioms Tristar3.LevelsFrame.star_BT_FB
#print axioms Tristar3.LevelsFrame.star_BT_FT
#print axioms Tristar3.LevelsFrame.star_BT_BF
#print axioms Tristar3.LevelsFrame.star_BT_BT
#print axioms Tristar3.LevelsFrame.star_BT_TF
#print axioms Tristar3.LevelsFrame.star_BT_TB
#print axioms Tristar3.LevelsFrame.star_TF_FB
#print axioms Tristar3.LevelsFrame.star_TF_FT
#print axioms Tristar3.LevelsFrame.star_TF_BF
#print axioms Tristar3.LevelsFrame.star_TF_BT
#print axioms Tristar3.LevelsFrame.star_TF_TF
#print axioms Tristar3.LevelsFrame.star_TF_TB
#print axioms Tristar3.LevelsFrame.star_TB_FB
#print axioms Tristar3.LevelsFrame.star_TB_FT
#print axioms Tristar3.LevelsFrame.star_TB_BF
#print axioms Tristar3.LevelsFrame.star_TB_BT
#print axioms Tristar3.LevelsFrame.star_TB_TF
#print axioms Tristar3.LevelsFrame.star_TB_TB
#print axioms Tristar3.LevelsFrame.star_TT_FB
#print axioms Tristar3.LevelsFrame.star_TT_FT
#print axioms Tristar3.LevelsFrame.star_TT_BF
#print axioms Tristar3.LevelsFrame.star_TT_BT
#print axioms Tristar3.LevelsFrame.star_TT_TF
#print axioms Tristar3.LevelsFrame.star_TT_TB
#print axioms Tristar3.LevelsFrame.lvl5at7_FB
#print axioms Tristar3.LevelsFrame.lvl5at7_FT
#print axioms Tristar3.LevelsFrame.lvl5at7_BF
#print axioms Tristar3.LevelsFrame.lvl5at7_BT
#print axioms Tristar3.LevelsFrame.lvl5at7_TF
#print axioms Tristar3.LevelsFrame.lvl5at7_TB
#print axioms Tristar3.LevelsFrame.lvl3atF_FB
#print axioms Tristar3.LevelsFrame.lvl3atF_FT
#print axioms Tristar3.LevelsFrame.lvl3atF_BF
#print axioms Tristar3.LevelsFrame.lvl3atF_BT
#print axioms Tristar3.LevelsFrame.lvl3atF_TF
#print axioms Tristar3.LevelsFrame.lvl3atF_TB
#print axioms Tristar3.LevelsFrame.lvl3atB_FB
#print axioms Tristar3.LevelsFrame.lvl3atB_FT
#print axioms Tristar3.LevelsFrame.lvl3atB_BF
#print axioms Tristar3.LevelsFrame.lvl3atB_BT
#print axioms Tristar3.LevelsFrame.lvl3atB_TF
#print axioms Tristar3.LevelsFrame.lvl3atB_TB
#print axioms Tristar3.LevelsFrame.lvl3atT_FB
#print axioms Tristar3.LevelsFrame.lvl3atT_FT
#print axioms Tristar3.LevelsFrame.lvl3atT_BF
#print axioms Tristar3.LevelsFrame.lvl3atT_BT
#print axioms Tristar3.LevelsFrame.lvl3atT_TF
#print axioms Tristar3.LevelsFrame.lvl3atT_TB
