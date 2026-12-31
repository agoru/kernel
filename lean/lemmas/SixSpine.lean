module

prelude
public import SpineSix
public import SpinePow
public import SpineShift
public import SpineCentre
public import Any3
public import Base6
public import SpineTurns
public import Ties

/-! The kernel's theorems as corollaries of the general lemmas: each reading of `SixRead`, a theorem of the kernel over
the eleven lines, proved from the lemmas of `Spine`, `SpineSix`, `SpinePow`, `SpineShift` and `SpineCentre`, over
exactly the letters and the lines its reading takes, its statement the reading's. -/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

namespace Tristar3
namespace Spine
namespace Kernel

section TriStar
variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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

include tri F B T K carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `tie_SF_x_y`: `Spine.Centre.lapF` read at the relabelling (F, B, T) -> (T, B, F) -/
theorem tie_SF_x_y (W : Word) :
    K (tri T T (tri T T (tri T T W))) (tri F F (tri F F (tri F F W))) :=
  (Spine.Centre.lapF carry pullF pullB meet nest eBFT eBTF eTBF W)

include tri F B T K carry pullF pullB eFTB eTFB eFBT meet nest in
/-- `tie_SF_x_z`: `Spine.Centre.lapF` read at the relabelling (F, B, T) -> (T, F, B) -/
theorem tie_SF_x_z (W : Word) :
    K (tri T T (tri T T (tri T T W))) (tri B B (tri B B (tri B B W))) :=
  (Spine.Centre.lapF carry pullF pullB meet nest eFBT eFTB eTFB W)

include tri F B T K carry pullF pullB eBTF eTFB eTBF meet nest in
/-- `tie_SF_y_z`: `Spine.Centre.lapF` read at the relabelling (F, B, T) -> (B, T, F), its sides exchanged -/
theorem tie_SF_y_z (W : Word) :
    K (tri F F (tri F F (tri F F W))) (tri B B (tri B B (tri B B W))) :=
  (Base6.symm meet nest pullF (Spine.Centre.lapF carry pullF pullB meet nest eTFB eTBF eBTF W))

include tri F B T K carry pullF pullB eBTF eFTB meet nest in
/-- `colour_F_yx`: `Spine.Six.swap_clause` over the exchanges `eFTB` and `eBTF` -/
theorem colour_F_yx (w : Word) :
    K (tri (tri F F F) (tri T T T) (tri (tri T T T) (tri T T T) w)) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri B B B) w)) :=
  (Spine.Six.swap_clause carry pullF pullB meet nest (Spine.Six.row3 carry pullF pullB meet nest (Spine.Six.clause2 carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eFTB) w) w) (Spine.Six.row3 carry pullF pullB meet nest (Spine.Six.clause2 carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eBTF) w) w) w)

include tri T K carry pullF pullB meet nest in
theorem tie_push {a b u v : Word} (h : K u v) :
    K (tri a b u) (tri a b v) :=
  (Base6.c3_of carry pullF pullB meet nest _ _ a b h)

include tri T K carry pullF pullB meet nest in
theorem tie_trans {a b c : Word} (h : K a b) (k : K b c) :
    K a c :=
  (Spine.trans (Base6.refl meet nest pullF) meet h k)

include tri T K carry pullF pullB meet nest in
theorem tie_back {a b : Word} (h : K a b) :
    K b a :=
  (Spine.symm (Base6.refl meet nest pullF) meet h)

include tri F B T K carry pullF pullB eBTF eFTB meet nest in
/-- `lv5F_yx`: `Spine.Pow.clause5` over the exchanges `eFTB` and `eBTF` -/
theorem lv5F_yx (w : Word) :
    K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) w)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri B B (tri B B B)) w)) :=
  (Spine.Pow.clause5 carry pullF pullB meet nest (Spine.Six.clause2 carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eFTB) w) (Spine.Six.clause2 carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eBTF) w) w)

include tri F B T K carry pullF pullB eBTF eFTB meet nest in
theorem twist_x_yzz (W : Word) :
    K (tri T T (tri T F (tri B B W))) (tri B F (tri F T (tri T T W))) :=
  (Spine.Six.conj3 carry pullF pullB meet nest (Spine.symm (Base6.refl meet nest pullF) meet (Base6.exch_of carry pullF pullB meet nest eBTF W)) (Spine.symm (Base6.refl meet nest pullF) meet (Base6.exch_of carry pullF pullB meet nest eFTB W)) (Spine.symm (Base6.refl meet nest pullF) meet (Base6.exch_of carry pullF pullB meet nest eFTB W)) W)

include tri F B T K carry pullF pullB eFTB meet nest in
/-- `hub6_xxxzzz`: one turn (the centre lemmas, `SpineCentre`) (`Spine.Centre.turn1_a` read at the relabelling (F, B, T) -> (T, B, F), its sides exchanged) -/
theorem hub6_xxxzzz (W : Word) :
    K (tri T T (tri T B (tri B B W))) (tri F F (tri F T (tri T T W))) :=
  (Base6.symm meet nest pullF (Spine.Centre.turn1_a carry pullF pullB meet nest eFTB W))

include tri F B T K carry pullF pullB eFTB eTBF meet nest in
/-- `hub6_xxzzzy`: a chain of 4 steps of its exchanges -/
theorem hub6_xxzzzy (W : Word) :
    K (tri T T (tri B B (tri B F W))) (tri F F (tri F T (tri T T W))) :=
  (Spine.trans (Base6.refl meet nest pullF) meet (Base6.c3_of carry pullF pullB meet nest _ _ T T (Spine.symm (Base6.refl meet nest pullF) meet (Base6.exch_of carry pullF pullB meet nest eTBF _))) (Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet (Base6.exch_of carry pullF pullB meet nest eFTB _)) (Spine.trans (Base6.refl meet nest pullF) meet (Spine.Six.shift4 carry pullF pullB meet nest (Spine.symm (Base6.refl meet nest pullF) meet ((Base6.exch_of carry pullF pullB meet nest eFTB) B)) F B _) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Spine.symm (Base6.refl meet nest pullF) meet (Base6.exch_of carry pullF pullB meet nest eFTB _))))))

include tri F B T K carry pullF pullB eBFT eTBF meet nest in
/-- `hub6_xzzzyy`: the exchange `eTBF`, then the turn of `eBFT` (`Spine.Centre.turn`) -/
theorem hub6_xzzzyy (W : Word) :
    K (tri T B (tri B B (tri F F W))) (tri F F (tri F T (tri T T W))) :=
  (Spine.trans (Base6.refl meet nest pullF) meet (Base6.exch_of carry pullF pullB meet nest eTBF _) (Spine.Centre.turn carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eBFT) _))

include tri F B T K carry pullF pullB eBTF eBFT eTBF meet nest in
/-- `hub6_yyyyyy`: `Spine.Centre.lapF` read at the relabelling (F, B, T) -> (T, B, F), its sides exchanged -/
theorem hub6_yyyyyy (W : Word) :
    K (tri F F (tri F F (tri F F W))) (tri T T (tri T T (tri T T W))) :=
  (Base6.symm meet nest pullF (Spine.Centre.lapF carry pullF pullB meet nest eBFT eBTF eTBF W))

include tri F B T K carry pullF pullB eTFB meet nest in
/-- `hub6_yyyzzz`: `Spine.Centre.turn1_a`, its sides exchanged -/
theorem hub6_yyyzzz (W : Word) :
    K (tri F F (tri F B (tri B B W))) (tri T T (tri T F (tri F F W))) :=
  (Base6.symm meet nest pullF (Spine.Centre.turn1_a carry pullF pullB meet nest eTFB W))

include tri F B T K carry pullF pullB eBTF eBFT eTBF meet nest in
theorem loop_T'T (W : Word) :
    K (tri F F (tri F T (tri T T (tri T T (tri T F (tri F F W)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T W)))))) :=
  (Spine.trans (Base6.refl meet nest pullF) meet (Base6.c3_of carry pullF pullB meet nest _ _ F F (Spine.Six.shift6 carry pullF pullB meet nest ((Kernel.tie_SF_x_y tri F B T K carry pullF pullB eBTF eBFT eTBF meet nest) F) F F _)) (Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet ((Kernel.tie_SF_x_y tri F B T K carry pullF pullB eBTF eBFT eTBF meet nest) _)) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Spine.symm (Base6.refl meet nest pullF) meet ((Kernel.tie_SF_x_y tri F B T K carry pullF pullB eBTF eBFT eTBF meet nest) _)))))))

include tri F B T K carry pullF pullB eFTB eBFT meet nest in
theorem merge_yx_zy (W : Word) :
    K (tri F F (tri T T (tri T B W))) (tri B B (tri F F (tri F T W))) :=
  (Spine.trans (Base6.refl meet nest pullF) meet (Base6.c3_of carry pullF pullB meet nest _ _ F F (Spine.symm (Base6.refl meet nest pullF) meet ((Base6.exch_of carry pullF pullB meet nest eFTB) _))) (Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet ((Base6.exch_of carry pullF pullB meet nest eBFT) _)) (Spine.Six.shift4 carry pullF pullB meet nest (Spine.symm (Base6.refl meet nest pullF) meet ((Base6.exch_of carry pullF pullB meet nest eBFT) T)) B T _)))

include tri F B T K carry pullF pullB eBFT eTBF meet nest in
/-- `merge_xz_zy`: the exchange `eTBF` twice, then `eBFT` -/
theorem merge_xz_zy (W : Word) :
    K (tri T T (tri B B (tri B F W))) (tri B B (tri F F (tri F T W))) :=
  (Spine.trans (Base6.refl meet nest pullF) meet (Spine.Six.shift4 carry pullF pullB meet nest ((Base6.exch_of carry pullF pullB meet nest eTBF) F) T F _) (Spine.trans (Base6.refl meet nest pullF) meet ((Base6.exch_of carry pullF pullB meet nest eTBF) _) (Base6.c3_of carry pullF pullB meet nest _ _ B B ((Base6.exch_of carry pullF pullB meet nest eBFT) _))))

include tri F B T K carry pullF pullB eFTB eTFB eTBF eFBT meet nest in
/-- `p2_yyyxxxyyyzzz`: `hub6_yyyzzz` after `yyyxxx`, then `loop_T'T` -/
theorem p2_yyyxxxyyyzzz (W : Word) :
    K (tri F F (tri F T (tri T T (tri F F (tri F B (tri B B W)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T W)))))) :=
  (Spine.trans (Base6.refl meet nest pullF) meet (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.c3_of carry pullF pullB meet nest _ _ T T ((Kernel.hub6_yyyzzz tri F B T K carry pullF pullB eTFB meet nest) _)))) ((Kernel.loop_T'T tri F B T K carry pullF pullB (RG.Any3.of_FBT_TBF_TFB_BTF carry pullF pullB meet nest eFBT eTBF eTFB) (RG.Any3.of_FBT_TBF_TFB_BFT carry pullF pullB meet nest eFBT eTBF eTFB) eTBF meet nest) _))

include tri F B T K carry pullF pullB eBTF eFTB meet nest in
/-- `square_central_y`: one pass (the centre lemmas, `SpineCentre`) -/
theorem square_central_y (P W : Word) :
    K (tri T T (tri T T (tri T T (tri F P W)))) (tri F T (tri T T (tri T T (tri T P W)))) :=
  (Spine.symm (Base6.refl meet nest pullF) meet (Spine.Centre.pass carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eFTB) (Base6.exch_of carry pullF pullB meet nest eBTF) P _))

include tri F B T K carry pullF pullB eBTF eFTB meet nest in
/-- `theta_YP_XT`: the turns of `eFTB` and of `eBTF` (`Spine.Centre.turn`) -/
theorem theta_YP_XT (U W : Word) :
    K (tri F F (tri F T (tri T T (tri T T (tri T U W))))) (tri T T (tri T T (tri T T (tri F F (tri F U W))))) :=
  (Spine.trans (Base6.refl meet nest pullF) meet (Spine.Centre.turn carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eFTB) _) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Spine.Six.shift6 carry pullF pullB meet nest ((Spine.Centre.turn carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eBTF)) U) T U _)))

include tri F B T K carry pullF pullB eTBF meet nest in
theorem mq_pbB_X {u v : Word} (h1 : K (tri u (tri T T B) (tri T T B)) (tri v (tri T T B) (tri T T B))) :
    K u v :=
  (pullB (tri T T B) (tri T T B) u v h1)

include tri F B T K carry pullF pullB eFTB meet nest in
/-- `mq_pbB_Y`: `mq_pbB_X` read at the relabelling (F, B, T) -> (B, T, F) -/
theorem mq_pbB_Y {u v : Word} (h1 : K (tri u (tri F F T) (tri F F T)) (tri v (tri F F T) (tri F F T))) :
    K u v :=
  @Kernel.mq_pbB_X Word tri B T F K carry pullF pullB eFTB meet nest u v h1

include tri F B T K carry pullF pullB eBFT meet nest in
/-- `mq_pbB_Z`: `mq_pbB_X` read at the relabelling (F, B, T) -> (T, F, B) -/
theorem mq_pbB_Z {u v : Word} (h1 : K (tri u (tri B B F) (tri B B F)) (tri v (tri B B F) (tri B B F))) :
    K u v :=
  @Kernel.mq_pbB_X Word tri T F B K carry pullF pullB eBFT meet nest u v h1

include tri F B T K carry pullF pullB eFBT meet nest in
theorem mq_pbF_X {u v : Word} (h1 : K (tri (tri T T B) (tri T T B) u) (tri (tri T T B) (tri T T B) v)) :
    K u v :=
  (pullF (tri T T B) (tri T T B) u v h1)

include tri F B T K carry pullF pullB eBTF meet nest in
/-- `mq_pbF_Y`: `mq_pbF_X` read at the relabelling (F, B, T) -> (B, T, F) -/
theorem mq_pbF_Y {u v : Word} (h1 : K (tri (tri F F T) (tri F F T) u) (tri (tri F F T) (tri F F T) v)) :
    K u v :=
  @Kernel.mq_pbF_X Word tri B T F K carry pullF pullB eBTF meet nest u v h1

include tri F B T K carry pullF pullB eTFB meet nest in
/-- `mq_pbF_Z`: `mq_pbF_X` read at the relabelling (F, B, T) -> (T, F, B) -/
theorem mq_pbF_Z {u v : Word} (h1 : K (tri (tri B B F) (tri B B F) u) (tri (tri B B F) (tri B B F) v)) :
    K u v :=
  @Kernel.mq_pbF_X Word tri T F B K carry pullF pullB eTFB meet nest u v h1

include tri T K carry pullF pullB meet nest in
theorem pbB3_x {u v : Word} (h1 : K (tri u (tri T T T) (tri T T T)) (tri v (tri T T T) (tri T T T))) :
    K u v :=
  (pullB (tri T T T) (tri T T T) u v h1)

include tri F T K carry pullF pullB meet nest in
/-- `pbB3_y`: `pbB3_x` read at the relabelling (F, B, T) -> (B, T, F) -/
theorem pbB3_y {u v : Word} (h1 : K (tri u (tri F F F) (tri F F F)) (tri v (tri F F F) (tri F F F))) :
    K u v :=
  @Kernel.pbB3_x Word tri F K carry pullF pullB meet nest u v h1

include tri B T K carry pullF pullB meet nest in
/-- `pbB3_z`: `pbB3_x` read at the relabelling (F, B, T) -> (F, T, B) -/
theorem pbB3_z {u v : Word} (h1 : K (tri u (tri B B B) (tri B B B)) (tri v (tri B B B) (tri B B B))) :
    K u v :=
  @Kernel.pbB3_x Word tri B K carry pullF pullB meet nest u v h1

include tri T K carry pullF pullB meet nest in
theorem pbB5_x {u v : Word} (h1 : K (tri u (tri T T (tri T T T)) (tri T T (tri T T T))) (tri v (tri T T (tri T T T)) (tri T T (tri T T T)))) :
    K u v :=
  (pullB (tri T T (tri T T T)) (tri T T (tri T T T)) u v h1)

include tri F T K carry pullF pullB meet nest in
/-- `pbB5_y`: `pbB5_x` read at the relabelling (F, B, T) -> (B, T, F) -/
theorem pbB5_y {u v : Word} (h1 : K (tri u (tri F F (tri F F F)) (tri F F (tri F F F))) (tri v (tri F F (tri F F F)) (tri F F (tri F F F)))) :
    K u v :=
  @Kernel.pbB5_x Word tri F K carry pullF pullB meet nest u v h1

include tri B T K carry pullF pullB meet nest in
/-- `pbB5_z`: `pbB5_x` read at the relabelling (F, B, T) -> (F, T, B) -/
theorem pbB5_z {u v : Word} (h1 : K (tri u (tri B B (tri B B B)) (tri B B (tri B B B))) (tri v (tri B B (tri B B B)) (tri B B (tri B B B)))) :
    K u v :=
  @Kernel.pbB5_x Word tri B K carry pullF pullB meet nest u v h1

include tri T K carry pullF pullB meet nest in
theorem pbF3_x {u v : Word} (h1 : K (tri (tri T T T) (tri T T T) u) (tri (tri T T T) (tri T T T) v)) :
    K u v :=
  (pullF (tri T T T) (tri T T T) u v h1)

include tri F T K carry pullF pullB meet nest in
/-- `pbF3_y`: `pbF3_x` read at the relabelling (F, B, T) -> (B, T, F) -/
theorem pbF3_y {u v : Word} (h1 : K (tri (tri F F F) (tri F F F) u) (tri (tri F F F) (tri F F F) v)) :
    K u v :=
  @Kernel.pbF3_x Word tri F K carry pullF pullB meet nest u v h1

include tri B T K carry pullF pullB meet nest in
/-- `pbF3_z`: `pbF3_x` read at the relabelling (F, B, T) -> (F, T, B) -/
theorem pbF3_z {u v : Word} (h1 : K (tri (tri B B B) (tri B B B) u) (tri (tri B B B) (tri B B B) v)) :
    K u v :=
  @Kernel.pbF3_x Word tri B K carry pullF pullB meet nest u v h1

include tri T K carry pullF pullB meet nest in
theorem pbF5_x {u v : Word} (h1 : K (tri (tri T T (tri T T T)) (tri T T (tri T T T)) u) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) v)) :
    K u v :=
  (pullF (tri T T (tri T T T)) (tri T T (tri T T T)) u v h1)

include tri F T K carry pullF pullB meet nest in
/-- `pbF5_y`: `pbF5_x` read at the relabelling (F, B, T) -> (B, T, F) -/
theorem pbF5_y {u v : Word} (h1 : K (tri (tri F F (tri F F F)) (tri F F (tri F F F)) u) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) v)) :
    K u v :=
  @Kernel.pbF5_x Word tri F K carry pullF pullB meet nest u v h1

include tri B T K carry pullF pullB meet nest in
/-- `pbF5_z`: `pbF5_x` read at the relabelling (F, B, T) -> (F, T, B) -/
theorem pbF5_z {u v : Word} (h1 : K (tri (tri B B (tri B B B)) (tri B B (tri B B B)) u) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) v)) :
    K u v :=
  @Kernel.pbF5_x Word tri B K carry pullF pullB meet nest u v h1

include tri F B T K carry pullF pullB eFTB eBFT eFBT meet nest in
/-- `tie_SB_y_z`: `Spine.Six.flip_rows` at `tie_SF_y_z` -/
theorem tie_SB_y_z (W : Word) :
    K (tri (tri (tri W F F) F F) F F) (tri (tri (tri W B B) B B) B B) :=
  (Spine.Six.flip_rows carry pullF pullB meet nest W W (Spine.Six.regstep pullF meet nest (Spine.Six.regstep pullF meet nest (Spine.Six.regstep pullF meet nest (Base6.refl meet nest pullF (tri W (tri F F (tri F F (tri F F W))) W))))) (Spine.Six.regstep pullF meet nest (Spine.Six.regstep pullF meet nest (Spine.Six.regstep pullF meet nest (Base6.refl meet nest pullF (tri W (tri B B (tri B B (tri B B W))) W))))) ((Kernel.tie_SF_y_z tri F B T K carry pullF pullB (RG.Any3.of_BFT_FBT_FTB_BTF carry pullF pullB meet nest eBFT eFBT eFTB) (RG.Any3.of_BFT_FBT_FTB_TFB carry pullF pullB meet nest eBFT eFBT eFTB) (RG.Any3.of_BFT_FBT_FTB_TBF carry pullF pullB meet nest eBFT eFBT eFTB) meet nest) W))

include tri F B T K carry pullF pullB eFTB eTFB eFBT meet nest in
/-- `tie_SB_x_y`: `tie_SB_y_z` read at the relabelling (F, B, T) -> (F, T, B), its sides exchanged -/
theorem tie_SB_x_y (W : Word) :
    K (tri (tri (tri W T T) T T) T T) (tri (tri (tri W F F) F F) F F) :=
  (Base6.symm meet nest pullF (tie_SB_y_z tri F T B K carry pullF pullB eFBT eTFB eFTB meet nest W))

end TriStar

end Kernel
end Spine
end Tristar3
