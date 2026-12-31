module

prelude
public import Base6
public import Orb3
public import TriB
public import TriC

/-! The twist as the six closed ties `[p q [q q q]] ~ [q q [q r q]]` (front `p`, cube `q`, back `r`; `eBTF` is the
twist), the lines of the prelude: every non-cyclic triple gives the other three. One theorem for each of the 18
non-cyclic triples and each tie it gives, each read off `Orb3`, `TriB` or `TriC` with the letters relabelled, the three
ties passed as the exchanges at every word (`Base6.exch_of`) and the exchange given read at its pivot; `c1`, `c3`,
`glue` are the derivations of `Base6`. No triple is singled out. The two cyclic triples give no other exchange, a fact
of a model, not proved here. -/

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
  TriB.xzzz (F := F) (B := B) (T := T) (c1 := (Base6.c1_of carry pullF pullB meet nest)) (c2 := carry) (c3 := (Base6.c3_of carry pullF pullB meet nest)) (pullF := pullF) (twist := (Base6.exch_of carry pullF pullB meet nest eBTF)) (meet := meet) (glue := (Base6.glue_of carry pullF pullB meet nest)) (nest := nest) (yxxx := (Base6.exch_of carry pullF pullB meet nest eFTB)) (zyyy := (Base6.exch_of carry pullF pullB meet nest eBFT)) B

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
  TriC.yxxx (F := F) (B := B) (T := T) (c1 := (Base6.c1_of carry pullF pullB meet nest)) (c2 := carry) (c3 := (Base6.c3_of carry pullF pullB meet nest)) (pullF := pullF) (twist := (Base6.exch_of carry pullF pullB meet nest eBTF)) (meet := meet) (glue := (Base6.glue_of carry pullF pullB meet nest)) (nest := nest) (zyyy := (Base6.exch_of carry pullF pullB meet nest eBFT)) (xzzz := (Base6.exch_of carry pullF pullB meet nest eTBF)) T

/-- `BFT BTF TBF` give `TFB` -/
theorem of_BFT_BTF_TBF_TFB {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  TriC.xyyy (F := F) (B := B) (T := T) (c1 := (Base6.c1_of carry pullF pullB meet nest)) (c2 := carry) (c3 := (Base6.c3_of carry pullF pullB meet nest)) (pullF := pullF) (twist := (Base6.exch_of carry pullF pullB meet nest eBTF)) (meet := meet) (glue := (Base6.glue_of carry pullF pullB meet nest)) (nest := nest) (zyyy := (Base6.exch_of carry pullF pullB meet nest eBFT)) (xzzz := (Base6.exch_of carry pullF pullB meet nest eTBF)) F

/-- `BFT BTF TBF` give `FBT` -/
theorem of_BFT_BTF_TBF_FBT {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  TriC.yzzz (F := F) (B := B) (T := T) (c1 := (Base6.c1_of carry pullF pullB meet nest)) (c2 := carry) (c3 := (Base6.c3_of carry pullF pullB meet nest)) (pullF := pullF) (twist := (Base6.exch_of carry pullF pullB meet nest eBTF)) (meet := meet) (glue := (Base6.glue_of carry pullF pullB meet nest)) (nest := nest) (zyyy := (Base6.exch_of carry pullF pullB meet nest eBFT)) (xzzz := (Base6.exch_of carry pullF pullB meet nest eTBF)) B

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

/-- `FTB TBF TFB` give `BFT` (`of_BFT_BTF_TBF_FTB` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem of_FTB_TBF_TFB_BFT {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  (of_BFT_BTF_TBF_FTB carry pullF pullB meet nest eTBF eTFB eFTB)

/-- `FTB TBF TFB` give `BTF` (`of_BFT_BTF_TBF_FBT` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem of_FTB_TBF_TFB_BTF {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} {F B T : Word}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  (of_BFT_BTF_TBF_FBT carry pullF pullB meet nest eTBF eTFB eFTB)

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

end Any3
end RG
end Tristar3
