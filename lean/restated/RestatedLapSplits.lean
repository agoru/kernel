module

prelude
public import Core
public import Frame
public import CubeClosings
public import Parts
public import Exchanges

/-! The lap power `L^|r|` split along a written string `r`, at `r = T F` and `r = T F B`, the lap `L` written `T^6`:
`s_5(r) rbar w ~ L^|r| w` (the split 5 + 1), `r s_5(rbar) w ~ L^|r| w` (1 + 5) and `s_3(r) s_3(rbar) w ~ L^|r| w`
(3 + 3). Each proof moves one block of six letters to its lap (`Frame.lap6`), passes the lap by one step where it must
(`CubeClosings.lapx_FT`, read backwards), and moves the brackets by `tsen` at the place where the block sits, one step
at a time. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000

namespace Tristar3
namespace Restated

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

/-- `T F^6 T w ~ T^8 w`: the block `F^6 T` is moved into the middle place, tied to `T^7` there by the lap of `F`, and
the brackets are moved back. -/
theorem LapSplits.core_TF (w : Word) :
    K (tri T F (tri F F (tri F F (tri F T w))))
      (tri T T (tri T T (tri T T (tri T T w)))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  -- tri T (F^6 T) w ~ tri T F (tri F F (tri F F (tri F T w)))
  have open1 : K (tri T (tri F F (tri F F (tri F F T))) w) (tri T F (tri F F (tri F F (tri F T w)))) :=
    trans _ _ _ (tsen T F F (tri F F (tri F F T)) w)
      (pf T F (trans _ _ _ (tsen F F F (tri F F T) w) (pf F F (tsen F F F T w))))
  -- tri T (T^7) w ~ tri T T (tri T T (tri T T (tri T T w)))
  have open2 : K (tri T (tri T T (tri T T (tri T T T))) w) (tri T T (tri T T (tri T T (tri T T w)))) :=
    trans _ _ _ (tsen T T T (tri T T (tri T T T)) w)
      (pf T T (trans _ _ _ (tsen T T T (tri T T T) w) (pf T T (tsen T T T T w))))
  -- the middle place: F^6 T ~ T^6 T, the lap of F
  have mid : K (tri T (tri F F (tri F F (tri F F T))) w) (tri T (tri T T (tri T T (tri T T T))) w) :=
    pushM _ _ T w (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF T)
  trans _ _ _ (sym _ _ open1) (trans _ _ _ mid open2)

/-- The split `5 + 1` along `T F`: `s_5(T F) (T F)bar w ~ L^2 w`, that is `T^5 F^5 F T w ~ T^12 w`. -/
theorem LapSplits.five_one_TF (w : Word) :
    K (tri T T (tri T T (tri T F (tri F F (tri F F (tri F T w))))))
      (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf T T (pf T T (LapSplits.core_TF pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w))

/-- The split `1 + 5` along `T F`: `(T F) s_5(F T) w ~ L^2 w`, that is `T F^6 T^5 w ~ T^12 w`. -/
theorem LapSplits.one_five_TF (w : Word) :
    K (tri T F (tri F F (tri F F (tri F T (tri T T (tri T T w))))))
      (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  LapSplits.core_TF pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT (tri T T (tri T T w))

/-- The split `3 + 3` along `T F`: `s_3(T F) s_3(F T) w ~ L^2 w`, that is `T^3 F^6 T^3 w ~ T^12 w`. -/
theorem LapSplits.three_three_TF (w : Word) :
    K (tri T T (tri T F (tri F F (tri F F (tri F T (tri T T w))))))
      (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  pf T T (LapSplits.core_TF pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT (tri T T w))

/-- The split `5 + 1` along `T F B`: `s_5(T F B) (T F B)bar w ~ L^3 w`, that is `T^5 F^5 B^5 B F T w ~ T^18 w`. The
block `B^6` goes to its lap (`Frame.lap6`), the lap of `T` is read back past `F` (`CubeClosings.lapx_FT`, read
backwards), and what is left is `T^2 (T F^6 T) T^6 w`, the core. -/
theorem LapSplits.five_one_TFB (w : Word) :
    K (tri T T (tri T T (tri T F (tri F F (tri F F (tri B B (tri B B (tri B B (tri F T w)))))))))
      (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  -- B^6 (F T w) ~ T^6 (F T w), the lap of B
  have s1 : K (tri B B (tri B B (tri B B (tri F T w)))) (tri T T (tri T T (tri T T (tri F T w)))) :=
    Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB (tri F T w)
  -- T^6 F T w ~ F T^6 T w
  have s2 : K (tri T T (tri T T (tri T T (tri F T w)))) (tri F T (tri T T (tri T T (tri T T w)))) :=
    sym _ _ (@Tristar3.CubeClosings.lapx_FT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest T w)
  -- T F^6 T (T^6 w) ~ T^8 (T^6 w)
  have s3 := LapSplits.core_TF pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT (tri T T (tri T T (tri T T w)))
  pf T T (pf T T (trans _ _ _ (pf T F (pf F F (pf F F (trans _ _ _ s1 s2)))) s3))

end
end Restated
end Tristar3
