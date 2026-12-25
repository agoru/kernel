module

prelude
public import Base6
public import Orb3
public import TriB
public import TriC

/-! The twist as the six closed ties `[p q [q q q]] ~ [q q [q r q]]` (front `p`, cube `q`, back `r`; `eBTF` is
the twist), the lines of the prelude: every non-cyclic triple gives the other three. One theorem for each of the 18
non-cyclic triples and each tie it gives, each read off `Orb3`, `TriB` or `TriC` with the letters relabelled, the
three ties passed as the exchanges at every word (`Base6.exch_of`) and the exchange given read at its pivot; `c1`,
`c3`, `glue` are the
derivations of `Base6`. No triple is singled out. The two cyclic triples give no other exchange, a fact of a model, not proved here.

A theorem whose statement is that of a theorem before it (in this file or in one it imports) read at a
relabelling of the letters `F`, `B`, `T`, its word variables put to words and its sides possibly exchanged, over
lines among its own, is that theorem applied (one application: the letters relabelled, each exchange as its
image, each word variable as its word, under `Base6.symm` when the sides are exchanged), unless its own proof
is as short or shorter; where it has a doc comment, that comment names the theorem it is read from.
-/

@[expose] public section

namespace Tristar3
namespace RG
namespace Any3

/-- `BTF FTB TBF` give `TFB` -/
theorem of_BTF_FTB_TBF_TFB {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  Orb3.xyyy (F := F) (B := B) (T := T) (c1 := (Base6.c1_of carry pullF pullB meet nest)) (c2 := carry) (c3 := (Base6.c3_of carry pullF pullB meet nest)) (pullF := pullF) (twist := (Base6.exch_of carry pullF pullB meet nest eBTF)) (meet := meet) (glue := (Base6.glue_of carry pullF pullB meet nest)) (nest := nest) (yxxx := (Base6.exch_of carry pullF pullB meet nest eFTB)) (xzzz := (Base6.exch_of carry pullF pullB meet nest eTBF)) F

/-- `BTF FTB TBF` give `BFT` -/
theorem of_BTF_FTB_TBF_BFT {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  Orb3.zyyy (F := F) (B := B) (T := T) (c1 := (Base6.c1_of carry pullF pullB meet nest)) (c2 := carry) (c3 := (Base6.c3_of carry pullF pullB meet nest)) (pullF := pullF) (pullB := pullB) (twist := (Base6.exch_of carry pullF pullB meet nest eBTF)) (meet := meet) (glue := (Base6.glue_of carry pullF pullB meet nest)) (nest := nest) (yxxx := (Base6.exch_of carry pullF pullB meet nest eFTB)) (xzzz := (Base6.exch_of carry pullF pullB meet nest eTBF)) F

/-- `BTF FTB TBF` give `FBT` -/
theorem of_BTF_FTB_TBF_FBT {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  Orb3.yzzz (F := F) (B := B) (T := T) (c1 := (Base6.c1_of carry pullF pullB meet nest)) (c2 := carry) (c3 := (Base6.c3_of carry pullF pullB meet nest)) (pullF := pullF) (pullB := pullB) (twist := (Base6.exch_of carry pullF pullB meet nest eBTF)) (meet := meet) (glue := (Base6.glue_of carry pullF pullB meet nest)) (nest := nest) (yxxx := (Base6.exch_of carry pullF pullB meet nest eFTB)) (xzzz := (Base6.exch_of carry pullF pullB meet nest eTBF)) B

/-- `BFT BTF FTB` give `TFB` -/
theorem of_BFT_BTF_FTB_TFB {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  TriB.xyyy (F := F) (B := B) (T := T) (c1 := (Base6.c1_of carry pullF pullB meet nest)) (c2 := carry) (c3 := (Base6.c3_of carry pullF pullB meet nest)) (pullF := pullF) (twist := (Base6.exch_of carry pullF pullB meet nest eBTF)) (meet := meet) (glue := (Base6.glue_of carry pullF pullB meet nest)) (nest := nest) (yxxx := (Base6.exch_of carry pullF pullB meet nest eFTB)) (zyyy := (Base6.exch_of carry pullF pullB meet nest eBFT)) F

/-- `BFT BTF FTB` give `TBF` -/
theorem of_BFT_BTF_FTB_TBF {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) :
    K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  TriB.xzzz (F := F) (B := B) (T := T) (c1 := (Base6.c1_of carry pullF pullB meet nest)) (c2 := carry) (c3 := (Base6.c3_of carry pullF pullB meet nest)) (pullF := pullF) (pullB := pullB) (twist := (Base6.exch_of carry pullF pullB meet nest eBTF)) (meet := meet) (glue := (Base6.glue_of carry pullF pullB meet nest)) (nest := nest) (yxxx := (Base6.exch_of carry pullF pullB meet nest eFTB)) (zyyy := (Base6.exch_of carry pullF pullB meet nest eBFT)) B

/-- `BFT BTF FTB` give `FBT` -/
theorem of_BFT_BTF_FTB_FBT {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  TriB.yzzz (F := F) (B := B) (T := T) (c1 := (Base6.c1_of carry pullF pullB meet nest)) (c2 := carry) (c3 := (Base6.c3_of carry pullF pullB meet nest)) (pullF := pullF) (twist := (Base6.exch_of carry pullF pullB meet nest eBTF)) (meet := meet) (glue := (Base6.glue_of carry pullF pullB meet nest)) (nest := nest) (yxxx := (Base6.exch_of carry pullF pullB meet nest eFTB)) (zyyy := (Base6.exch_of carry pullF pullB meet nest eBFT)) B

/-- `BFT BTF TBF` give `FTB` -/
theorem of_BFT_BTF_TBF_FTB {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  TriC.yxxx (F := F) (B := B) (T := T) (c1 := (Base6.c1_of carry pullF pullB meet nest)) (c2 := carry) (c3 := (Base6.c3_of carry pullF pullB meet nest)) (pullF := pullF) (pullB := pullB) (twist := (Base6.exch_of carry pullF pullB meet nest eBTF)) (meet := meet) (glue := (Base6.glue_of carry pullF pullB meet nest)) (nest := nest) (zyyy := (Base6.exch_of carry pullF pullB meet nest eBFT)) (xzzz := (Base6.exch_of carry pullF pullB meet nest eTBF)) T

/-- `BFT BTF TBF` give `TFB` -/
theorem of_BFT_BTF_TBF_TFB {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  TriC.xyyy (F := F) (B := B) (T := T) (c1 := (Base6.c1_of carry pullF pullB meet nest)) (c2 := carry) (c3 := (Base6.c3_of carry pullF pullB meet nest)) (pullF := pullF) (pullB := pullB) (twist := (Base6.exch_of carry pullF pullB meet nest eBTF)) (meet := meet) (glue := (Base6.glue_of carry pullF pullB meet nest)) (nest := nest) (zyyy := (Base6.exch_of carry pullF pullB meet nest eBFT)) (xzzz := (Base6.exch_of carry pullF pullB meet nest eTBF)) F

/-- `BFT BTF TBF` give `FBT` -/
theorem of_BFT_BTF_TBF_FBT {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  TriC.yzzz (F := F) (B := B) (T := T) (c1 := (Base6.c1_of carry pullF pullB meet nest)) (c2 := carry) (c3 := (Base6.c3_of carry pullF pullB meet nest)) (pullF := pullF) (twist := (Base6.exch_of carry pullF pullB meet nest eBTF)) (meet := meet) (glue := (Base6.glue_of carry pullF pullB meet nest)) (nest := nest) (zyyy := (Base6.exch_of carry pullF pullB meet nest eBFT)) (xzzz := (Base6.exch_of carry pullF pullB meet nest eTBF)) B

/-- `BTF FBT TBF` give `BFT` (`of_BTF_FTB_TBF_TFB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem of_BTF_FBT_TBF_BFT {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  (of_BTF_FTB_TBF_TFB carry pullF pullB meet nest eTBF eFBT eBTF)

/-- `BTF FBT TBF` give `TFB` (`of_BTF_FTB_TBF_BFT` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem of_BTF_FBT_TBF_TFB {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  (of_BTF_FTB_TBF_BFT carry pullF pullB meet nest eTBF eFBT eBTF)

/-- `BTF FBT TBF` give `FTB` (`of_BTF_FTB_TBF_FBT` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem of_BTF_FBT_TBF_FTB {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  (of_BTF_FTB_TBF_FBT carry pullF pullB meet nest eTBF eFBT eBTF)

/-- `FBT TBF TFB` give `BFT` (`of_BFT_BTF_FTB_TFB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem of_FBT_TBF_TFB_BFT {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  (of_BFT_BTF_FTB_TFB carry pullF pullB meet nest eTFB eTBF eFBT)

/-- `FBT TBF TFB` give `BTF` (`of_BFT_BTF_FTB_TBF` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem of_FBT_TBF_TFB_BTF {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  (of_BFT_BTF_FTB_TBF carry pullF pullB meet nest eTFB eTBF eFBT)

/-- `FBT TBF TFB` give `FTB` (`of_BFT_BTF_FTB_FBT` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem of_FBT_TBF_TFB_FTB {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  (of_BFT_BTF_FTB_FBT carry pullF pullB meet nest eTFB eTBF eFBT)

/-- `BTF TBF TFB` give `FBT` (`of_BFT_BTF_TBF_FTB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem of_BTF_TBF_TFB_FBT {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  (of_BFT_BTF_TBF_FTB carry pullF pullB meet nest eTFB eTBF eBTF)

/-- `BTF TBF TFB` give `BFT` (`of_BFT_BTF_TBF_TFB` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem of_BTF_TBF_TFB_BFT {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  (of_BFT_BTF_TBF_TFB carry pullF pullB meet nest eTFB eTBF eBTF)

/-- `BTF TBF TFB` give `FTB` (`of_BFT_BTF_TBF_FBT` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem of_BTF_TBF_TFB_FTB {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  (of_BFT_BTF_TBF_FBT carry pullF pullB meet nest eTFB eTBF eBTF)

/-- `BTF FTB TFB` give `TBF` (`of_BTF_FTB_TBF_TFB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem of_BTF_FTB_TFB_TBF {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  (of_BTF_FTB_TBF_TFB carry pullF pullB meet nest eFTB eBTF eTFB)

/-- `BTF FTB TFB` give `FBT` (`of_BTF_FTB_TBF_BFT` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem of_BTF_FTB_TFB_FBT {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  (of_BTF_FTB_TBF_BFT carry pullF pullB meet nest eFTB eBTF eTFB)

/-- `BTF FTB TFB` give `BFT` (`of_BTF_FTB_TBF_FBT` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem of_BTF_FTB_TFB_BFT {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  (of_BTF_FTB_TBF_FBT carry pullF pullB meet nest eFTB eBTF eTFB)

/-- `BTF FBT FTB` give `TBF` (`of_BFT_BTF_FTB_TFB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem of_BTF_FBT_FTB_TBF {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) :
    K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  (of_BFT_BTF_FTB_TFB carry pullF pullB meet nest eFBT eFTB eBTF)

/-- `BTF FBT FTB` give `TFB` (`of_BFT_BTF_FTB_TBF` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem of_BTF_FBT_FTB_TFB {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  (of_BFT_BTF_FTB_TBF carry pullF pullB meet nest eFBT eFTB eBTF)

/-- `BTF FBT FTB` give `BFT` (`of_BFT_BTF_FTB_FBT` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem of_BTF_FBT_FTB_BFT {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  (of_BFT_BTF_FTB_FBT carry pullF pullB meet nest eFBT eFTB eBTF)

/-- `FBT FTB TFB` give `BTF` (`of_BFT_BTF_TBF_FTB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem of_FBT_FTB_TFB_BTF {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  (of_BFT_BTF_TBF_FTB carry pullF pullB meet nest eFBT eFTB eTFB)

/-- `FBT FTB TFB` give `TBF` (`of_BFT_BTF_TBF_TFB` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem of_FBT_FTB_TFB_TBF {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  (of_BFT_BTF_TBF_TFB carry pullF pullB meet nest eFBT eFTB eTFB)

/-- `FBT FTB TFB` give `BFT` (`of_BFT_BTF_TBF_FBT` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem of_FBT_FTB_TFB_BFT {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  (of_BFT_BTF_TBF_FBT carry pullF pullB meet nest eFBT eFTB eTFB)

/-- `BFT FTB TFB` give `FBT` (`of_BTF_FTB_TBF_TFB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem of_BFT_FTB_TFB_FBT {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  (of_BTF_FTB_TBF_TFB carry pullF pullB meet nest eTFB eBFT eFTB)

/-- `BFT FTB TFB` give `TBF` (`of_BTF_FTB_TBF_BFT` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem of_BFT_FTB_TFB_TBF {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  (of_BTF_FTB_TBF_BFT carry pullF pullB meet nest eTFB eBFT eFTB)

/-- `BFT FTB TFB` give `BTF` (`of_BTF_FTB_TBF_FBT` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem of_BFT_FTB_TFB_BTF {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  (of_BTF_FTB_TBF_FBT carry pullF pullB meet nest eTFB eBFT eFTB)

/-- `BFT TBF TFB` give `FBT` (`of_BFT_BTF_FTB_TFB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem of_BFT_TBF_TFB_FBT {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  (of_BFT_BTF_FTB_TFB carry pullF pullB meet nest eTBF eTFB eBFT)

/-- `BFT TBF TFB` give `FTB` (`of_BFT_BTF_FTB_TBF` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem of_BFT_TBF_TFB_FTB {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  (of_BFT_BTF_FTB_TBF carry pullF pullB meet nest eTBF eTFB eBFT)

/-- `BFT TBF TFB` give `BTF` (`of_BFT_BTF_FTB_FBT` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem of_BFT_TBF_TFB_BTF {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  (of_BFT_BTF_FTB_FBT carry pullF pullB meet nest eTBF eTFB eBFT)

/-- `FTB TBF TFB` give `BFT` (`of_BFT_BTF_TBF_FTB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem of_FTB_TBF_TFB_BFT {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  (of_BFT_BTF_TBF_FTB carry pullF pullB meet nest eTBF eTFB eFTB)

/-- `FTB TBF TFB` give `FBT` (`of_BFT_BTF_TBF_TFB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem of_FTB_TBF_TFB_FBT {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  (of_BFT_BTF_TBF_TFB carry pullF pullB meet nest eTBF eTFB eFTB)

/-- `FTB TBF TFB` give `BTF` (`of_BFT_BTF_TBF_FBT` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem of_FTB_TBF_TFB_BTF {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  (of_BFT_BTF_TBF_FBT carry pullF pullB meet nest eTBF eTFB eFTB)

/-- `BFT FBT TBF` give `BTF` (`of_BTF_FTB_TBF_TFB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem of_BFT_FBT_TBF_BTF {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  (of_BTF_FTB_TBF_TFB carry pullF pullB meet nest eFBT eTBF eBFT)

/-- `BFT FBT TBF` give `FTB` (`of_BTF_FTB_TBF_BFT` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem of_BFT_FBT_TBF_FTB {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  (of_BTF_FTB_TBF_BFT carry pullF pullB meet nest eFBT eTBF eBFT)

/-- `BFT FBT TBF` give `TFB` (`of_BTF_FTB_TBF_FBT` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem of_BFT_FBT_TBF_TFB {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  (of_BTF_FTB_TBF_FBT carry pullF pullB meet nest eFBT eTBF eBFT)

/-- `FBT FTB TBF` give `BTF` (`of_BFT_BTF_FTB_TFB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem of_FBT_FTB_TBF_BTF {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  (of_BFT_BTF_FTB_TFB carry pullF pullB meet nest eFTB eFBT eTBF)

/-- `FBT FTB TBF` give `BFT` (`of_BFT_BTF_FTB_TBF` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem of_FBT_FTB_TBF_BFT {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  (of_BFT_BTF_FTB_TBF carry pullF pullB meet nest eFTB eFBT eTBF)

/-- `FBT FTB TBF` give `TFB` (`of_BFT_BTF_FTB_FBT` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem of_FBT_FTB_TBF_TFB {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  (of_BFT_BTF_FTB_FBT carry pullF pullB meet nest eFTB eFBT eTBF)

/-- `BFT FBT FTB` give `TBF` (`of_BFT_BTF_TBF_FTB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem of_BFT_FBT_FTB_TBF {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) :
    K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  (of_BFT_BTF_TBF_FTB carry pullF pullB meet nest eFTB eFBT eBFT)

/-- `BFT FBT FTB` give `BTF` (`of_BFT_BTF_TBF_TFB` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem of_BFT_FBT_FTB_BTF {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  (of_BFT_BTF_TBF_TFB carry pullF pullB meet nest eFTB eFBT eBFT)

/-- `BFT FBT FTB` give `TFB` (`of_BFT_BTF_TBF_FBT` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem of_BFT_FBT_FTB_TFB {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  (of_BFT_BTF_TBF_FBT carry pullF pullB meet nest eFTB eFBT eBFT)

/-- `BFT FBT TFB` give `FTB` (`of_BTF_FTB_TBF_TFB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem of_BFT_FBT_TFB_FTB {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  (of_BTF_FTB_TBF_TFB carry pullF pullB meet nest eBFT eTFB eFBT)

/-- `BFT FBT TFB` give `BTF` (`of_BTF_FTB_TBF_BFT` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem of_BFT_FBT_TFB_BTF {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  (of_BTF_FTB_TBF_BFT carry pullF pullB meet nest eBFT eTFB eFBT)

/-- `BFT FBT TFB` give `TBF` (`of_BTF_FTB_TBF_FBT` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem of_BFT_FBT_TFB_TBF {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  (of_BTF_FTB_TBF_FBT carry pullF pullB meet nest eBFT eTFB eFBT)

/-- `BFT BTF TFB` give `FTB` (`of_BFT_BTF_FTB_TFB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem of_BFT_BTF_TFB_FTB {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  (of_BFT_BTF_FTB_TFB carry pullF pullB meet nest eBTF eBFT eTFB)

/-- `BFT BTF TFB` give `FBT` (`of_BFT_BTF_FTB_TBF` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem of_BFT_BTF_TFB_FBT {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  (of_BFT_BTF_FTB_TBF carry pullF pullB meet nest eBTF eBFT eTFB)

/-- `BFT BTF TFB` give `TBF` (`of_BFT_BTF_FTB_FBT` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem of_BFT_BTF_TFB_TBF {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  (of_BFT_BTF_FTB_FBT carry pullF pullB meet nest eBTF eBFT eTFB)

/-- `BFT BTF FBT` give `TFB` (`of_BFT_BTF_TBF_FTB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem of_BFT_BTF_FBT_TFB {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  (of_BFT_BTF_TBF_FTB carry pullF pullB meet nest eBTF eBFT eFBT)

/-- `BFT BTF FBT` give `FTB` (`of_BFT_BTF_TBF_TFB` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem of_BFT_BTF_FBT_FTB {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  (of_BFT_BTF_TBF_TFB carry pullF pullB meet nest eBTF eBFT eFBT)

/-- `BFT BTF FBT` give `TBF` (`of_BFT_BTF_TBF_FBT` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem of_BFT_BTF_FBT_TBF {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) :
    K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  (of_BFT_BTF_TBF_FBT carry pullF pullB meet nest eBTF eBFT eFBT)

end Any3
end RG
end Tristar3
