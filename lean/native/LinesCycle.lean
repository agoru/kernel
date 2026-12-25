module

prelude
public import LinesLaws
public import NativeCycle

/-! The theorems of `NativeCycle` read over the prelude's eleven lines, written by `gen_read.py`:
each rule of the law the theorem is stated at passed as its derivation from the lines (`Base6`, `LinesLaw`), the
word variables an exchange names read at the letters, and the theorem's own premises kept as premises. Each reading
is a `def` over the lines its body uses. -/

set_option linter.defProp false
set_option linter.unusedVariables false

@[expose] public noncomputable section

namespace Tristar3
namespace Lines

section Lines
-- signature
variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
-- carrier: push inside, pull outside
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
-- exchanges: the twist at every cube, both ways, each one closed tie at the cube's letter (at every word: Base6.exch_of)
variable (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
  (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
  (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
  (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
  (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
  (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
-- centre
variable (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))

def twin_cycle_letters_F_XX_YY_x := fun {x : Word} {y : Word} hub_xy_x => @Tristar3.twin_cycle_letters_F_XX_YY_x Word tri x y K hub_xy_x
def cyc_36 := fun {x : Word} {y : Word} {z : Word} hub_xz_x => @Tristar3.cyc_36 Word tri x y z K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) hub_xz_x
def cyc_37 := fun {x : Word} {y : Word} {z : Word} hub_xy_x hub_xz_x => @Tristar3.cyc_37 Word tri x y z K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) hub_xy_x hub_xz_x
def cyc_32 := fun {x : Word} {y : Word} {z : Word} hub_xy_x hub_xy_y hub_xz_y => @Tristar3.cyc_32 Word tri x y z K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 z w_2 w_3) hub_xy_x hub_xy_y hub_xz_y
def cyc_27 := fun {x : Word} {y : Word} hub_xy_x => @Tristar3.cyc_27 Word tri x y K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) hub_xy_x
def twin_cycle_letters_F_XX_ZZ_y := fun {x : Word} {y : Word} {z : Word} hub_xz_y => @Tristar3.twin_cycle_letters_F_XX_ZZ_y Word tri x y z K hub_xz_y
def twin_cycle_letters_F_XX_YY_z := fun {x : Word} {y : Word} {z : Word} hub_xy_z => @Tristar3.twin_cycle_letters_F_XX_YY_z Word tri x y z K hub_xy_z
def twin_cycle_letters_F_XX_ZZ_x := fun {x : Word} {z : Word} hub_xz_x => @Tristar3.twin_cycle_letters_F_XX_ZZ_x Word tri x z K hub_xz_x
def twin_cycle_letters_F_YY_ZZ_z := fun {x : Word} {y : Word} {z : Word} hub_xy_z hub_xz_z => @Tristar3.twin_cycle_letters_F_YY_ZZ_z Word tri x y z K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) hub_xy_z hub_xz_z
def twin_cycle_letters_F_XX_ZZ_z := fun {x : Word} {z : Word} hub_xz_z => @Tristar3.twin_cycle_letters_F_XX_ZZ_z Word tri x z K hub_xz_z
def cyc_24 := fun {x : Word} {y : Word} hub_xy_x => @Tristar3.cyc_24 Word tri x y K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) hub_xy_x
def twin_cycle_letters_F_XX_YY_y := fun {x : Word} {y : Word} hub_xy_y => @Tristar3.twin_cycle_letters_F_XX_YY_y Word tri x y K hub_xy_y
def twin_cycle_letters_F_YY_ZZ_y := fun {x : Word} {y : Word} {z : Word} hub_xy_y hub_xz_y => @Tristar3.twin_cycle_letters_F_YY_ZZ_y Word tri x y z K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) hub_xy_y hub_xz_y
def cyc_34 := fun {x : Word} {y : Word} {z : Word} hub_xy_x hub_xy_y hub_xz_y => @Tristar3.cyc_34 Word tri x y z K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 z w_2 w_3) hub_xy_x hub_xy_y hub_xz_y
def cyc_23 := fun {x : Word} {y : Word} hub_xy_x => @Tristar3.cyc_23 Word tri x y K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) hub_xy_x
def cyc_28 := fun {x : Word} {y : Word} {z : Word} hub_xy_x => @Tristar3.cyc_28 Word tri x y z K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) hub_xy_x
def twin_cycle_letters_F_YY_ZZ_x := fun {x : Word} {y : Word} {z : Word} hub_xy_x hub_xz_x => @Tristar3.twin_cycle_letters_F_YY_ZZ_x Word tri x y z K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) hub_xy_x hub_xz_x
def cyc_26 := fun {x : Word} {y : Word} {z : Word} hub_xy_x => @Tristar3.cyc_26 Word tri x y z K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) hub_xy_x
def cyc_21 := fun {x : Word} {y : Word} hub_xy_x => @Tristar3.cyc_21 Word tri x y K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) hub_xy_x

end Lines
end Lines
end Tristar3
