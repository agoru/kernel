module

public import RestatedSpineTurns
public import RestatedLoops
public import RestatedLinearLevels
public import RestatedCubeTurns
public import RestatedStar

/-!
# The proofs of the theorems of `Challenge`

Each theorem of `Challenge` has the statement of a theorem of the library, and is proved by that theorem applied to its
binders in the library's order; the docstring of each section of `Challenge` names the library's theorems. The library's
files start with `prelude` and import nothing of Lean's core library, which this file imports only because the export
that the comparator reads needs it; the proofs name the library's derivations alone and use no axiom.
-/

set_option linter.unusedVariables false

@[expose] public section

namespace TernaryKernel

section

variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
variable (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c))
variable (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v)
variable (sym : ∀ (a b : Word), K a b → K b a)
variable (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e))
variable (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e)))
variable (trans : ∀ (a b c : Word), K a b → K b c → K a c)
variable (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
variable (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
variable (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
variable (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
variable (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
variable (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))

/-! ## The turns at the letters (Corollary 3.4) -/

section
include tri F B T K pushM pullM sym nest tsen trans eFTB
theorem Spine.Centre.turn2_c (w : Word) : K (tri F F (tri F T (tri T T w))) (tri T T (tri T B (tri B B w))) :=
  @Tristar3.Restated.Spine.Centre.turn2_c Word tri K F B T pushM pullM sym nest tsen trans eFTB w
theorem Spine.Centre.turn_TB (Y : Word) : K (tri (tri F F F) (tri T T T) Y) (tri (tri T T T) (tri B B B) Y) :=
  @Tristar3.Restated.Spine.Centre.turn_TB Word tri K F B T pushM pullM sym nest tsen trans eFTB Y
end

include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB in
theorem Spine.Centre.turn_cycle_mirror (Y : Word) : K (tri (tri B B B) (tri T T T) Y) (tri (tri F F F) (tri B B B) Y)
    :=
  @Tristar3.Restated.Spine.Centre.turn_cycle_mirror Word tri K F B T pushM pullM sym nest tsen trans eBTF eTFB Y

section
include tri F B T K pushM pullM sym nest tsen trans eBTF
theorem Spine.Centre.turn1_c (w : Word) : K (tri B B (tri B T (tri T T w))) (tri T T (tri T F (tri F F w))) :=
  @Tristar3.Restated.Spine.Centre.turn1_c Word tri K F B T pushM pullM sym nest tsen trans eBTF w
theorem Spine.Centre.turn_TF (w : Word) : K (tri (tri B B B) (tri T T T) w) (tri (tri T T T) (tri F F F) w) :=
  @Tristar3.Restated.Spine.Centre.turn_TF Word tri K F B T pushM pullM sym nest tsen trans eBTF w
end

section
include tri F B T K pushM pullM sym nest tsen trans eTFB
theorem Spine.Centre.turn1_a (w : Word) : K (tri T T (tri T F (tri F F w))) (tri F F (tri F B (tri B B w))) :=
  @Tristar3.Restated.Spine.Centre.turn1_a Word tri K F B T pushM pullM sym nest tsen trans eTFB w
theorem Spine.Centre.turn_FB (w : Word) : K (tri (tri T T T) (tri F F F) w) (tri (tri F F F) (tri B B B) w) :=
  @Tristar3.Restated.Spine.Centre.turn_FB Word tri K F B T pushM pullM sym nest tsen trans eTFB w
end

section
include tri F B T K pushM pullM sym nest tsen trans eFBT
theorem Spine.Centre.turn1_b (w : Word) : K (tri F F (tri F B (tri B B w))) (tri B B (tri B T (tri T T w))) :=
  @Tristar3.Restated.Spine.Centre.turn1_b Word tri K F B T pushM pullM sym nest tsen trans eFBT w
theorem Spine.Centre.turn_BT (Y : Word) : K (tri (tri F F F) (tri B B B) Y) (tri (tri B B B) (tri T T T) Y) :=
  @Tristar3.Restated.Spine.Centre.turn_BT Word tri K F B T pushM pullM sym nest tsen trans eFBT Y
end

section
include tri F B T K pushM pullM sym nest tsen trans eBFT
theorem Spine.Centre.turn2_b (w : Word) : K (tri B B (tri B F (tri F F w))) (tri F F (tri F T (tri T T w))) :=
  @Tristar3.Restated.Spine.Centre.turn2_b Word tri K F B T pushM pullM sym nest tsen trans eBFT w
theorem Spine.Centre.turn_FT (Y : Word) : K (tri (tri B B B) (tri F F F) Y) (tri (tri F F F) (tri T T T) Y) :=
  @Tristar3.Restated.Spine.Centre.turn_FT Word tri K F B T pushM pullM sym nest tsen trans eBFT Y
end

include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT eFBT in
theorem Spine.Centre.cube1 (w : Word) : K (tri T T (tri T F (tri F F (tri T T (tri T F (tri F F (tri T T (tri T F (tri
    F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  @Tristar3.Restated.Spine.Centre.cube1 Word tri K F B T pushM pullM sym nest tsen trans eBTF eFTB eBFT eFBT w

section
include tri F B T K pushM pullM sym nest tsen trans eTBF
theorem Spine.Centre.turn_BF (Y : Word) : K (tri (tri T T T) (tri B B B) Y) (tri (tri B B B) (tri F F F) Y) :=
  @Tristar3.Restated.Spine.Centre.turn_BF Word tri K F B T pushM pullM sym nest tsen trans eTBF Y
theorem Spine.Centre.turn2_a (w : Word) : K (tri T T (tri T B (tri B B w))) (tri B B (tri B F (tri F F w))) :=
  @Tristar3.Restated.Spine.Centre.turn2_a Word tri K F B T pushM pullM sym nest tsen trans eTBF w
end

section
include tri F B T K pushM pullM sym nest tsen trans eFTB eBFT eFBT
theorem Spine.Centre.prod12 (w : Word) : K (tri T T (tri T F (tri F F (tri T T (tri T B (tri B B w)))))) (tri T T (tri
    T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Spine.Centre.prod12 Word tri K F B T pushM pullM sym nest tsen trans eFTB eBFT eFBT w
theorem Spine.Centre.lapB (w : Word) : K (tri B B (tri B B (tri B B w))) (tri T T (tri T T (tri T T w))) :=
  @Tristar3.Restated.Spine.Centre.lapB Word tri K F B T pushM pullM sym nest tsen trans eFTB eBFT eFBT w
end

include tri F B T K pushM pullM sym nest tsen trans eFTB eBFT in
theorem Spine.Centre.square1 (w : Word) : K (tri T T (tri T F (tri F F (tri T T (tri T F (tri F F w)))))) (tri T T
    (tri T T (tri T T (tri T T (tri T B (tri B B w)))))) :=
  @Tristar3.Restated.Spine.Centre.square1 Word tri K F B T pushM pullM sym nest tsen trans eFTB eBFT w

include tri F B T K pushM pullM sym nest tsen trans eFTB eTBF in
theorem Spine.Centre.turn_cycle (Y : Word) : K (tri (tri F F F) (tri T T T) Y) (tri (tri B B B) (tri F F F) Y) :=
  @Tristar3.Restated.Spine.Centre.turn_cycle Word tri K F B T pushM pullM sym nest tsen trans eFTB eTBF Y

include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eFBT in
theorem Spine.Centre.lapF (w : Word) : K (tri F F (tri F F (tri F F w))) (tri T T (tri T T (tri T T w))) :=
  @Tristar3.Restated.Spine.Centre.lapF Word tri K F B T pushM pullM sym nest tsen trans eBTF eBFT eFBT w

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
theorem Loops.back_F2 (w : Word) : K (tri F F (tri (tri T T T) F (tri F F (tri (tri B B B) F w)))) (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.back_F2 Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.back_B1 (w : Word) : K (tri B (tri F F F) (tri B B (tri B (tri T T T) (tri B B w)))) (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.back_B1 Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.lap_F (w : Word) : K (tri F F (tri F F (tri F F w))) (tri T T (tri T T (tri T T w))) :=
  @Tristar3.Restated.Loops.lap_F Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.square_BBT (w : Word) : K (tri (tri B B T) (tri B B T) (tri (tri F F F) (tri B B B) (tri B B (tri (tri F
    F F) B w)))) (tri B B (tri (tri F F F) B (tri (tri F F F) (tri B B B) (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.square_BBT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.back_B2 (w : Word) : K (tri B B (tri (tri F F F) B (tri B B (tri (tri T T T) B w)))) (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.back_B2 Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.square_TTB (w : Word) : K (tri (tri T T B) (tri T T B) (tri (tri F F F) (tri T T T) (tri T T (tri (tri F
    F F) T w)))) (tri T T (tri (tri F F F) T (tri (tri F F F) (tri T T T) (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.square_TTB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.back_F0 (w : Word) : K (tri (tri T T T) (tri F F F) (tri (tri B B B) (tri F F F) w)) (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.back_F0 Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.square_FTF (w : Word) : K (tri (tri F T F) (tri F T F) (tri F F (tri (tri T T T) F (tri F (tri B B B)
    (tri F F w))))) (tri F (tri B B B) (tri F F (tri F F (tri (tri T T T) F (tri T T (tri T T (tri T T w))))))) :=
  @Tristar3.Restated.Loops.square_FTF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.hexagon_BTF (w : Word) : K (tri (tri B T F) (tri B T F) (tri F F (tri (tri T T T) F (tri F (tri T T T)
    (tri F F (tri (tri T T T) (tri F F F) w)))))) (tri (tri T T T) (tri F F F) (tri F (tri T T T) (tri F F (tri F F
    (tri (tri T T T) F (tri T T (tri T T (tri T T w)))))))) :=
  @Tristar3.Restated.Loops.hexagon_BTF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    w
theorem Loops.back_T2 (w : Word) : K (tri T T (tri (tri B B B) T (tri T T (tri (tri F F F) T w)))) (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.back_T2 Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.square_FBB (w : Word) : K (tri (tri F B B) (tri F B B) (tri B (tri F F F) (tri B B (tri (tri T T T) (tri
    B B B) w)))) (tri (tri T T T) (tri B B B) (tri B (tri F F F) (tri B B (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.square_FBB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.square_BTB (w : Word) : K (tri (tri B T B) (tri B T B) (tri B B (tri (tri T T T) B (tri B (tri F F F)
    (tri B B w))))) (tri B (tri F F F) (tri B B (tri B B (tri (tri T T T) B (tri T T (tri T T (tri T T w))))))) :=
  @Tristar3.Restated.Loops.square_BTB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.back_B0 (w : Word) : K (tri (tri F F F) (tri B B B) (tri (tri T T T) (tri B B B) w)) (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.back_B0 Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.hexagon_BFT (w : Word) : K (tri (tri B F T) (tri B F T) (tri T T (tri (tri F F F) T (tri T (tri F F F)
    (tri T T (tri (tri F F F) (tri T T T) w)))))) (tri (tri F F F) (tri T T T) (tri T (tri F F F) (tri T T (tri T T
    (tri (tri F F F) T (tri T T (tri T T (tri T T w)))))))) :=
  @Tristar3.Restated.Loops.hexagon_BFT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    w
theorem Loops.square_BFB (w : Word) : K (tri (tri B F B) (tri B F B) (tri B B (tri (tri F F F) B (tri B (tri T T T)
    (tri B B w))))) (tri B (tri T T T) (tri B B (tri B B (tri (tri F F F) B (tri T T (tri T T (tri T T w))))))) :=
  @Tristar3.Restated.Loops.square_BFB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.square_TFT (w : Word) : K (tri (tri T F T) (tri T F T) (tri T T (tri (tri F F F) T (tri T (tri B B B)
    (tri T T w))))) (tri T (tri B B B) (tri T T (tri T T (tri (tri F F F) T (tri T T (tri T T (tri T T w))))))) :=
  @Tristar3.Restated.Loops.square_TFT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.square_FFT (w : Word) : K (tri (tri F F T) (tri F F T) (tri (tri B B B) (tri F F F) (tri F F (tri (tri B
    B B) F w)))) (tri F F (tri (tri B B B) F (tri (tri B B B) (tri F F F) (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.square_FFT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.square_TBB (w : Word) : K (tri (tri T B B) (tri T B B) (tri B (tri T T T) (tri B B (tri (tri F F F) (tri
    B B B) w)))) (tri (tri F F F) (tri B B B) (tri B (tri T T T) (tri B B (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.square_TBB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.square_BTT (w : Word) : K (tri (tri B T T) (tri B T T) (tri T (tri B B B) (tri T T (tri (tri F F F) (tri
    T T T) w)))) (tri (tri F F F) (tri T T T) (tri T (tri B B B) (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.square_BTT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.square_BBF (w : Word) : K (tri (tri B B F) (tri B B F) (tri (tri T T T) (tri B B B) (tri B B (tri (tri T
    T T) B w)))) (tri B B (tri (tri T T T) B (tri (tri T T T) (tri B B B) (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.square_BBF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.lap_B (w : Word) : K (tri B B (tri B B (tri B B w))) (tri T T (tri T T (tri T T w))) :=
  @Tristar3.Restated.Loops.lap_B Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.back_F1 (w : Word) : K (tri F (tri T T T) (tri F F (tri F (tri B B B) (tri F F w)))) (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.back_F1 Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.hexagon_FTB (w : Word) : K (tri (tri F T B) (tri F T B) (tri (tri T T T) (tri F F F) (tri F F (tri (tri
    B B B) F (tri F (tri B B B) (tri F F w)))))) (tri F (tri B B B) (tri F F (tri F F (tri (tri B B B) F (tri (tri T T
    T) (tri F F F) (tri T T (tri T T (tri T T w)))))))) :=
  @Tristar3.Restated.Loops.hexagon_FTB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    w
theorem Loops.square_FBF (w : Word) : K (tri (tri F B F) (tri F B F) (tri F F (tri (tri B B B) F (tri F (tri T T T)
    (tri F F w))))) (tri F (tri T T T) (tri F F (tri F F (tri (tri B B B) F (tri T T (tri T T (tri T T w))))))) :=
  @Tristar3.Restated.Loops.square_FBF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.hexagon_FBT (w : Word) : K (tri (tri F B T) (tri F B T) (tri T T (tri (tri B B B) T (tri T (tri B B B)
    (tri T T (tri (tri B B B) (tri T T T) w)))))) (tri (tri B B B) (tri T T T) (tri T (tri B B B) (tri T T (tri T T
    (tri (tri B B B) T (tri T T (tri T T (tri T T w)))))))) :=
  @Tristar3.Restated.Loops.hexagon_FBT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    w
theorem Loops.square_FTT (w : Word) : K (tri (tri F T T) (tri F T T) (tri T (tri F F F) (tri T T (tri (tri B B B) (tri
    T T T) w)))) (tri (tri B B B) (tri T T T) (tri T (tri F F F) (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.square_FTT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.square_TTF (w : Word) : K (tri (tri T T F) (tri T T F) (tri (tri B B B) (tri T T T) (tri T T (tri (tri B
    B B) T w)))) (tri T T (tri (tri B B B) T (tri (tri B B B) (tri T T T) (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.square_TTF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.back_T1 (w : Word) : K (tri T (tri B B B) (tri T T (tri T (tri F F F) (tri T T w)))) (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.back_T1 Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.hexagon_TFB (w : Word) : K (tri (tri T F B) (tri T F B) (tri (tri F F F) (tri T T T) (tri T T (tri (tri
    B B B) T (tri T (tri B B B) (tri T T w)))))) (tri T (tri B B B) (tri T T (tri T T (tri (tri B B B) T (tri (tri F F
    F) (tri T T T) (tri T T (tri T T (tri T T w)))))))) :=
  @Tristar3.Restated.Loops.hexagon_TFB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    w
theorem Loops.square_FFB (w : Word) : K (tri (tri F F B) (tri F F B) (tri (tri T T T) (tri F F F) (tri F F (tri (tri T
    T T) F w)))) (tri F F (tri (tri T T T) F (tri (tri T T T) (tri F F F) (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.square_FFB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.square_BFF (w : Word) : K (tri (tri B F F) (tri B F F) (tri F (tri B B B) (tri F F (tri (tri T T T) (tri
    F F F) w)))) (tri (tri T T T) (tri F F F) (tri F (tri B B B) (tri F F (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.square_BFF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.back_T0 (w : Word) : K (tri (tri B B B) (tri T T T) (tri (tri F F F) (tri T T T) w)) (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.back_T0 Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.square_TFF (w : Word) : K (tri (tri T F F) (tri T F F) (tri F (tri T T T) (tri F F (tri (tri B B B) (tri
    F F F) w)))) (tri (tri B B B) (tri F F F) (tri F (tri T T T) (tri F F (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Loops.square_TFF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.square_TBT (w : Word) : K (tri (tri T B T) (tri T B T) (tri T T (tri (tri B B B) T (tri T (tri F F F)
    (tri T T w))))) (tri T (tri F F F) (tri T T (tri T T (tri (tri B B B) T (tri T T (tri T T (tri T T w))))))) :=
  @Tristar3.Restated.Loops.square_TBT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.turn_FB (w : Word) : K (tri (tri T T T) (tri F F F) w) (tri (tri F F F) (tri B B B) w) :=
  @Tristar3.Restated.Loops.turn_FB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Loops.hexagon_TBF (w : Word) : K (tri (tri T B F) (tri T B F) (tri (tri B B B) (tri T T T) (tri T T (tri (tri
    F F F) T (tri T (tri F F F) (tri T T w)))))) (tri T (tri F F F) (tri T T (tri T T (tri (tri F F F) T (tri (tri B B
    B) (tri T T T) (tri T T (tri T T (tri T T w)))))))) :=
  @Tristar3.Restated.Loops.hexagon_TBF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    w
theorem Loops.turn_TF (w : Word) : K (tri (tri B B B) (tri T T T) w) (tri (tri T T T) (tri F F F) w) :=
  @Tristar3.Restated.Loops.turn_TF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
end

/-! ## The odd powers from the eleventh to the 21st (Derived rule 3.7; Metatheorem C.2, item 4) -/

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
theorem LinearLevels.lvl11_BF (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri F F (tri F
    F (tri F F (tri F F (tri F F F))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri F F (tri F F
    (tri F F (tri F F (tri F F F))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri F F (tri F F
    (tri F F (tri F F (tri F F F))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri T T (tri T T (tri
    T T (tri T T (tri T T T))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl11_BF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl11_BT (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri T T (tri T
    T (tri T T (tri T T (tri T T T))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri T T (tri T T
    (tri T T (tri T T (tri T T T))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri T T (tri T T
    (tri T T (tri T T (tri T T T))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri F F (tri F F (tri
    F F (tri F F (tri F F F))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl11_BT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl11_FB (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri B B (tri B
    B (tri B B (tri B B (tri B B B))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri B B (tri B B
    (tri B B (tri B B (tri B B B))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri B B (tri B B
    (tri B B (tri B B (tri B B B))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri T T (tri T T (tri
    T T (tri T T (tri T T T))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl11_FB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl11_FT (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri T T (tri T
    T (tri T T (tri T T (tri T T T))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri T T (tri T T
    (tri T T (tri T T (tri T T T))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri T T (tri T T
    (tri T T (tri T T (tri T T T))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri B B (tri B B (tri
    B B (tri B B (tri B B B))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl11_FT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl11_TB (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri B B (tri B
    B (tri B B (tri B B (tri B B B))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri B B (tri B B
    (tri B B (tri B B (tri B B B))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri B B (tri B B
    (tri B B (tri B B (tri B B B))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri F F (tri F F (tri
    F F (tri F F (tri F F F))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl11_TB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl11_TF (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri F F (tri F
    F (tri F F (tri F F (tri F F F))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri F F (tri F F
    (tri F F (tri F F (tri F F F))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri F F (tri F F
    (tri F F (tri F F (tri F F F))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri B B (tri B B (tri
    B B (tri B B (tri B B B))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl11_TF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl13_BF (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri F
    F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) w)) (tri (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F F)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F F)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl13_BF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl13_BT (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) w)) (tri (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T T T)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T T)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl13_BT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl13_FB (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri B
    B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) w)) (tri (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B B)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B B)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl13_FB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl13_FT (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) w)) (tri (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T T T)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T T)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl13_FT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl13_TB (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri B
    B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) w)) (tri (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B B)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B B)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl13_TB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl13_TF (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri F
    F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) w)) (tri (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F F)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F F)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl13_TF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl15_BF (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F F))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri F F (tri F F (tri F
    F (tri F F (tri F F (tri F F (tri F F F))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl15_BF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl15_BT (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T T))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri T T (tri T T (tri T
    T (tri T T (tri T T (tri T T (tri T T T))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl15_BT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl15_FB (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B B))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri B B (tri B B (tri B
    B (tri B B (tri B B (tri B B (tri B B B))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl15_FB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl15_FT (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T T))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri T T (tri T T (tri T
    T (tri T T (tri T T (tri T T (tri T T T))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl15_FT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl15_TB (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B B))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri B B (tri B B (tri B
    B (tri B B (tri B B (tri B B (tri B B B))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl15_TB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl15_TF (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F F))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri F F (tri F F (tri F
    F (tri F F (tri F F (tri F F (tri F F F))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl15_TF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl17_BF (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B B)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri (tri F F (tri
    F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F F)))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F F)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri (tri F F (tri
    F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T T)))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl17_BF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl17_BT (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B B)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri (tri T T (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T T)))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri
    T T T)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri (tri T T (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F F)))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl17_BT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl17_FB (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F F)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri (tri B B (tri
    B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B B)))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B B)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri (tri B B (tri
    B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T T)))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl17_FB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl17_FT (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F F)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri (tri T T (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T T)))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri
    T T T)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri (tri T T (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B B)))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl17_FT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl17_TB (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri
    T T T)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri (tri B B (tri
    B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B B)))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B B)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri (tri B B (tri
    B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F F)))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl17_TB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl17_TF (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri
    T T T)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri (tri F F (tri
    F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F F)))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F F)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri (tri F F (tri
    F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B B)))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl17_TF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl19_BF (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B (tri B B B))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri F
    F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) w)) (tri (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri F F (tri F F (tri F F (tri F F (tri
    F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F (tri F F (tri F F F))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T))))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl19_BF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl19_BT (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B (tri B B B))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) w)) (tri (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri T T (tri T T (tri T T (tri T T (tri
    T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri
    T T (tri T T (tri T T T))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F))))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl19_BT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl19_FB (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F (tri F F F))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri B
    B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) w)) (tri (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri B B (tri B B (tri B B (tri B B (tri
    B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B (tri B B (tri B B B))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T))))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl19_FB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl19_FT (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F (tri F F F))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) w)) (tri (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri T T (tri T T (tri T T (tri T T (tri
    T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri
    T T (tri T T (tri T T T))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B))))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl19_FT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl19_TB (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri
    T T (tri T T T))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri B
    B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) w)) (tri (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri B B (tri B B (tri B B (tri B B (tri
    B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B (tri B B (tri B B B))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F))))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl19_TB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl19_TF (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri
    T T (tri T T T))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri F
    F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) w)) (tri (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri F F (tri F F (tri F F (tri F F (tri
    F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F (tri F F (tri F F F))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B))))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl19_TF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl21_BF (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B (tri B B (tri B B B)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F F)))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F
    F F)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F)))))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))))
    (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl21_BF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl21_BT (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B (tri B B (tri B B B)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T T T)))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T
    T T)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T)))))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))))
    (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri F
    F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl21_BT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl21_FB (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F (tri F F (tri F F F)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B B)))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B
    B B)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B)))))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))))
    (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl21_FB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl21_FT (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F (tri F F (tri F F F)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T T T)))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T
    T T)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T)))))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))))
    (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri B
    B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl21_FT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl21_TB (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri
    T T (tri T T (tri T T T)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B B)))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B
    B B)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B)))))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))))
    (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri F
    F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl21_TB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl21_TF (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri
    T T (tri T T (tri T T T)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F F)))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F
    F F)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F)))))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))))
    (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri B
    B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl21_TF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
end

/-! ## The cubes against the turn (Proposition 5.5) -/

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
theorem CubeTurns.sc55_TB (a w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T (tri T a w))))))))))))) (tri T B (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B a w))))))))))))) :=
  @Tristar3.Restated.CubeTurns.sc55_TB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.revd_BFT (a w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri T T (tri T a
    w)))))))) (tri T T (tri T F (tri F F (tri B B (tri B B (tri B B (tri B B (tri B a w)))))))) :=
  @Tristar3.Restated.CubeTurns.revd_BFT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.sc35_TB (a w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T a
    w)))))))) (tri T T (tri T B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B a w)))))))) :=
  @Tristar3.Restated.CubeTurns.sc35_TB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.revd_TBF (a w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T B (tri B B (tri F F (tri F a
    w)))))))) (tri F F (tri F B (tri B B (tri T T (tri T T (tri T T (tri T T (tri T a w)))))))) :=
  @Tristar3.Restated.CubeTurns.revd_TBF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.revd_FBT (a w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri T T (tri T a
    w)))))))) (tri T T (tri T B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F a w)))))))) :=
  @Tristar3.Restated.CubeTurns.revd_FBT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.comm_FT_F (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri T T (tri T T
    (tri T T (tri F F (tri F F (tri F F w)))))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F T (tri T T (tri T T (tri T T (tri T T w)))))))))))) :=
  @Tristar3.Restated.CubeTurns.comm_FT_F Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem CubeTurns.comm_FB_F (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B
    (tri B B (tri F F (tri F F (tri F F w)))))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F B (tri B B (tri B B (tri B B (tri B B w)))))))))))) :=
  @Tristar3.Restated.CubeTurns.comm_FB_F Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem CubeTurns.sc55_FT (a w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F (tri F a w))))))))))))) (tri F T (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T a w))))))))))))) :=
  @Tristar3.Restated.CubeTurns.sc55_FT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.revd_FTB (a w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri B B (tri B a
    w)))))))) (tri B B (tri B T (tri T T (tri F F (tri F F (tri F F (tri F F (tri F a w)))))))) :=
  @Tristar3.Restated.CubeTurns.revd_FTB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.keep_BT (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B T (tri T T (tri T T (tri T T (tri
    T T w))))))))) (tri B B (tri B T (tri T T (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) :=
  @Tristar3.Restated.CubeTurns.keep_BT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    w
theorem CubeTurns.comm_BT_B (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B T (tri T T (tri T T (tri T T
    (tri T T (tri B B (tri B B (tri B B w)))))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B T (tri T T (tri T T (tri T T (tri T T w)))))))))))) :=
  @Tristar3.Restated.CubeTurns.comm_BT_B Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem CubeTurns.comm_BF_F (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F w)))))))))))) (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B (tri B B
    (tri B F (tri F F (tri F F (tri F F (tri F F w)))))))))))) :=
  @Tristar3.Restated.CubeTurns.comm_BF_F Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem CubeTurns.rev_BFT (a w : Word) : K (tri B B (tri B F (tri F F (tri T T (tri T a w))))) (tri T T (tri T F (tri
    F F (tri B B (tri B a w))))) :=
  @Tristar3.Restated.CubeTurns.rev_BFT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.revd_TFB (a w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T F (tri F F (tri B B (tri B a
    w)))))))) (tri B B (tri B F (tri F F (tri T T (tri T T (tri T T (tri T T (tri T a w)))))))) :=
  @Tristar3.Restated.CubeTurns.revd_TFB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.comm_FB_B (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B w)))))))))))) (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F
    (tri F B (tri B B (tri B B (tri B B (tri B B w)))))))))))) :=
  @Tristar3.Restated.CubeTurns.comm_FB_B Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem CubeTurns.revd_BTF (a w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B T (tri T T (tri F F (tri F a
    w)))))))) (tri F F (tri F T (tri T T (tri B B (tri B B (tri B B (tri B B (tri B a w)))))))) :=
  @Tristar3.Restated.CubeTurns.revd_BTF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.sc55_BT (a w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B (tri B a w))))))))))))) (tri B T (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T a w))))))))))))) :=
  @Tristar3.Restated.CubeTurns.sc55_BT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.comm_TF_B (w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T F (tri F F (tri F F (tri F F
    (tri F F (tri B B (tri B B (tri B B w)))))))))))) (tri B B (tri B B (tri B B (tri T T (tri T T (tri T T (tri T T
    (tri T F (tri F F (tri F F (tri F F (tri F F w)))))))))))) :=
  @Tristar3.Restated.CubeTurns.comm_TF_B Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem CubeTurns.comm_TB_B (w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B w)))))))))))) (tri B B (tri B B (tri B B (tri T T (tri T T (tri T T (tri T T
    (tri T B (tri B B (tri B B (tri B B (tri B B w)))))))))))) :=
  @Tristar3.Restated.CubeTurns.comm_TB_B Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem CubeTurns.keep_BF (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F F (tri
    F F w))))))))) (tri B B (tri B F (tri F F (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) :=
  @Tristar3.Restated.CubeTurns.keep_BF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    w
theorem CubeTurns.comm_BT_F (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B T (tri T T (tri T T (tri T T
    (tri T T (tri F F (tri F F (tri F F w)))))))))))) (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B (tri B B
    (tri B T (tri T T (tri T T (tri T T (tri T T w)))))))))))) :=
  @Tristar3.Restated.CubeTurns.comm_BT_F Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem CubeTurns.comm_BT_T (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B T (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))))))))) (tri T T (tri T T (tri T T (tri B B (tri B B (tri B B (tri B B
    (tri B T (tri T T (tri T T (tri T T (tri T T w)))))))))))) :=
  @Tristar3.Restated.CubeTurns.comm_BT_T Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem CubeTurns.rev_TFB (a w : Word) : K (tri T T (tri T F (tri F F (tri B B (tri B a w))))) (tri B B (tri B F (tri
    F F (tri T T (tri T a w))))) :=
  @Tristar3.Restated.CubeTurns.rev_TFB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.keep_FB (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri
    B B w))))))))) (tri F F (tri F B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))) :=
  @Tristar3.Restated.CubeTurns.keep_FB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    w
theorem CubeTurns.comm_FT_T (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))))))))) (tri T T (tri T T (tri T T (tri F F (tri F F (tri F F (tri F F
    (tri F T (tri T T (tri T T (tri T T (tri T T w)))))))))))) :=
  @Tristar3.Restated.CubeTurns.comm_FT_T Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem CubeTurns.comm_TB_T (w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T B (tri B B (tri B B (tri B B
    (tri B B (tri T T (tri T T (tri T T w)))))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T B (tri B B (tri B B (tri B B (tri B B w)))))))))))) :=
  @Tristar3.Restated.CubeTurns.comm_TB_T Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem CubeTurns.sc55_TF (a w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T (tri T a w))))))))))))) (tri T F (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F a w))))))))))))) :=
  @Tristar3.Restated.CubeTurns.sc55_TF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.sc35_FB (a w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F a
    w)))))))) (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B a w)))))))) :=
  @Tristar3.Restated.CubeTurns.sc35_FB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.rev_BTF (a w : Word) : K (tri B B (tri B T (tri T T (tri F F (tri F a w))))) (tri F F (tri F T (tri
    T T (tri B B (tri B a w))))) :=
  @Tristar3.Restated.CubeTurns.rev_BTF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.rev_FBT (a w : Word) : K (tri F F (tri F B (tri B B (tri T T (tri T a w))))) (tri T T (tri T B (tri
    B B (tri F F (tri F a w))))) :=
  @Tristar3.Restated.CubeTurns.rev_FBT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.sc35_BF (a w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B a
    w)))))))) (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F a w)))))))) :=
  @Tristar3.Restated.CubeTurns.sc35_BF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.sc55_BF (a w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B (tri B a w))))))))))))) (tri B F (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F a w))))))))))))) :=
  @Tristar3.Restated.CubeTurns.sc55_BF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.comm_FB_T (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B
    (tri B B (tri T T (tri T T (tri T T w)))))))))))) (tri T T (tri T T (tri T T (tri F F (tri F F (tri F F (tri F F
    (tri F B (tri B B (tri B B (tri B B (tri B B w)))))))))))) :=
  @Tristar3.Restated.CubeTurns.comm_FB_T Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem CubeTurns.comm_FT_B (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri T T (tri T T
    (tri T T (tri B B (tri B B (tri B B w)))))))))))) (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F
    (tri F T (tri T T (tri T T (tri T T (tri T T w)))))))))))) :=
  @Tristar3.Restated.CubeTurns.comm_FT_B Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem CubeTurns.rev_TBF (a w : Word) : K (tri T T (tri T B (tri B B (tri F F (tri F a w))))) (tri F F (tri F B (tri
    B B (tri T T (tri T a w))))) :=
  @Tristar3.Restated.CubeTurns.rev_TBF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.keep_TF (w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T F (tri F F (tri F F (tri F F (tri
    F F w))))))))) (tri T T (tri T F (tri F F (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  @Tristar3.Restated.CubeTurns.keep_TF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    w
theorem CubeTurns.comm_TB_F (w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T B (tri B B (tri B B (tri B B
    (tri B B (tri F F (tri F F (tri F F w)))))))))))) (tri F F (tri F F (tri F F (tri T T (tri T T (tri T T (tri T T
    (tri T B (tri B B (tri B B (tri B B (tri B B w)))))))))))) :=
  @Tristar3.Restated.CubeTurns.comm_TB_F Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem CubeTurns.keep_FT (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri T T (tri T T (tri
    T T w))))))))) (tri F F (tri F T (tri T T (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))) :=
  @Tristar3.Restated.CubeTurns.keep_FT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    w
theorem CubeTurns.keep_TB (w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T B (tri B B (tri B B (tri B B (tri
    B B w))))))))) (tri T T (tri T B (tri B B (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  @Tristar3.Restated.CubeTurns.keep_TB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    w
theorem CubeTurns.comm_BF_B (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F F
    (tri F F (tri B B (tri B B (tri B B w)))))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B F (tri F F (tri F F (tri F F (tri F F w)))))))))))) :=
  @Tristar3.Restated.CubeTurns.comm_BF_B Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem CubeTurns.comm_TF_T (w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T F (tri F F (tri F F (tri F F
    (tri F F (tri T T (tri T T (tri T T w)))))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T F (tri F F (tri F F (tri F F (tri F F w)))))))))))) :=
  @Tristar3.Restated.CubeTurns.comm_TF_T Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem CubeTurns.sc55_FB (a w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F (tri F a w))))))))))))) (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B a w))))))))))))) :=
  @Tristar3.Restated.CubeTurns.sc55_FB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.rev_FTB (a w : Word) : K (tri F F (tri F T (tri T T (tri B B (tri B a w))))) (tri B B (tri B T (tri
    T T (tri F F (tri F a w))))) :=
  @Tristar3.Restated.CubeTurns.rev_FTB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.comm_TF_F (w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T F (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F w)))))))))))) (tri F F (tri F F (tri F F (tri T T (tri T T (tri T T (tri T T
    (tri T F (tri F F (tri F F (tri F F (tri F F w)))))))))))) :=
  @Tristar3.Restated.CubeTurns.comm_TF_F Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem CubeTurns.sc35_BT (a w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B a
    w)))))))) (tri B B (tri B T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T a w)))))))) :=
  @Tristar3.Restated.CubeTurns.sc35_BT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.comm_BF_T (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F F
    (tri F F (tri T T (tri T T (tri T T w)))))))))))) (tri T T (tri T T (tri T T (tri B B (tri B B (tri B B (tri B B
    (tri B F (tri F F (tri F F (tri F F (tri F F w)))))))))))) :=
  @Tristar3.Restated.CubeTurns.comm_BF_T Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem CubeTurns.sc35_FT (a w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F a
    w)))))))) (tri F F (tri F T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T a w)))))))) :=
  @Tristar3.Restated.CubeTurns.sc35_FT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
theorem CubeTurns.sc35_TF (a w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T a
    w)))))))) (tri T T (tri T F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F a w)))))))) :=
  @Tristar3.Restated.CubeTurns.sc35_TF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
    a w
end

/-! ## The cube clause at two depths (Derived rule 5.12; Metatheorem 5.11, item 3) -/

include tri K pushM pullM sym nest tsen trans in
theorem Star.star_frame {X Y Z : Word} (h : K (tri Y X (tri X X X)) (tri X X (tri X Z X))) (w : Word) : K (tri Y (tri
    X X X) w) (tri (tri X X X) Z w) :=
  @Tristar3.Restated.Star.star_frame Word tri K pushM pullM sym nest tsen trans X Y Z h w

include tri F B T K pushM pullM sym nest tsen trans eBTF in
theorem Star.star_BTF (w : Word) : K (tri B (tri T T T) w) (tri (tri T T T) F w) :=
  @Tristar3.Restated.Star.star_BTF Word tri F B T K pushM pullM sym nest tsen trans eBTF w

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
theorem Star.star2_FTB (w : Word) : K (tri (tri F F F) (tri (tri T T T) (tri T T T) (tri T T T)) w) (tri (tri (tri T T
    T) (tri T T T) (tri T T T)) (tri B B B) w) :=
  @Tristar3.Restated.Star.star2_FTB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Star.star2_FBT (w : Word) : K (tri (tri F F F) (tri (tri B B B) (tri B B B) (tri B B B)) w) (tri (tri (tri B B
    B) (tri B B B) (tri B B B)) (tri T T T) w) :=
  @Tristar3.Restated.Star.star2_FBT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Star.star2_BFT (w : Word) : K (tri (tri B B B) (tri (tri F F F) (tri F F F) (tri F F F)) w) (tri (tri (tri F F
    F) (tri F F F) (tri F F F)) (tri T T T) w) :=
  @Tristar3.Restated.Star.star2_BFT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Star.star2_BTF (w : Word) : K (tri (tri B B B) (tri (tri T T T) (tri T T T) (tri T T T)) w) (tri (tri (tri T T
    T) (tri T T T) (tri T T T)) (tri F F F) w) :=
  @Tristar3.Restated.Star.star2_BTF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Star.star2_TFB (w : Word) : K (tri (tri T T T) (tri (tri F F F) (tri F F F) (tri F F F)) w) (tri (tri (tri F F
    F) (tri F F F) (tri F F F)) (tri B B B) w) :=
  @Tristar3.Restated.Star.star2_TFB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
theorem Star.star2_TBF (w : Word) : K (tri (tri T T T) (tri (tri B B B) (tri B B B) (tri B B B)) w) (tri (tri (tri B B
    B) (tri B B B) (tri B B B)) (tri F F F) w) :=
  @Tristar3.Restated.Star.star2_TBF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT w
end

include tri F B T K pushM pullM sym nest tsen trans eFTB in
theorem Star.star_FTB (w : Word) : K (tri F (tri T T T) w) (tri (tri T T T) B w) :=
  @Tristar3.Restated.Star.star_FTB Word tri F B T K pushM pullM sym nest tsen trans eFTB w

include tri F B T K pushM pullM sym nest tsen trans eBFT in
theorem Star.star_BFT (w : Word) : K (tri B (tri F F F) w) (tri (tri F F F) T w) :=
  @Tristar3.Restated.Star.star_BFT Word tri F B T K pushM pullM sym nest tsen trans eBFT w

include tri F B T K pushM pullM sym nest tsen trans eTFB in
theorem Star.star_TFB (w : Word) : K (tri T (tri F F F) w) (tri (tri F F F) B w) :=
  @Tristar3.Restated.Star.star_TFB Word tri F B T K pushM pullM sym nest tsen trans eTFB w

include tri F B T K pushM pullM sym nest tsen trans eTBF in
theorem Star.star_TBF (w : Word) : K (tri T (tri B B B) w) (tri (tri B B B) F w) :=
  @Tristar3.Restated.Star.star_TBF Word tri F B T K pushM pullM sym nest tsen trans eTBF w

include tri F B T K pushM pullM sym nest tsen trans eFBT in
theorem Star.star_FBT (w : Word) : K (tri F (tri B B B) w) (tri (tri B B B) T w) :=
  @Tristar3.Restated.Star.star_FBT Word tri F B T K pushM pullM sym nest tsen trans eFBT w

end

end TernaryKernel
