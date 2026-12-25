module

prelude
public import LinesLaws
public import NativeBraidLaw

/-! The theorems of `NativeBraidLaw` read over the prelude's eleven lines, written by `gen_read.py`:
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

def Braid.Twelve3_wclose_comb_z := fun {x : Word} {y : Word} {z : Word} (w' : Word) => @Tristar3.Braid.Twelve3_wclose_comb_z Word tri x y z K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 z w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 z w_2 w_3) w'
def Braid.Twelve3_wclose_comb_x := fun {x : Word} {y : Word} {z : Word} (w' : Word) => @Tristar3.Braid.Twelve3_wclose_comb_x Word tri x y z K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 y w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 z w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 z w_2 w_3) w'
def Braid.Rung3_turn_r1 := fun {x : Word} {z : Word} (w : Word) => @Tristar3.Braid.Rung3_turn_r1 Word tri x z K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 z w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 z w_2 w_3) w
def Braid.Twelve3_wclose_comb_x' := fun {z : Word} (w' : Word) => @Tristar3.Braid.Twelve3_wclose_comb_x' Word tri z K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 z w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 z w_2 w_3) w'
def Braid.Twelve3_wclose_comb_z' := fun {x : Word} (w' : Word) => @Tristar3.Braid.Twelve3_wclose_comb_z' Word tri x K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) w'
def Braid.Twelve3_wclose_comb_y' := fun {y : Word} (w' : Word) => @Tristar3.Braid.Twelve3_wclose_comb_y' Word tri y K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 y w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) w'
def Braid.Rung3_step_in := fun {x : Word} {z : Word} (u : Word) (c : Word) (v : Word) => @Tristar3.Braid.Rung3_step_in Word tri x z K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 z w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 z w_2 w_3) u c v
def Braid.Rung3_half_r3 := fun {x : Word} {z : Word} (w : Word) => @Tristar3.Braid.Rung3_half_r3 Word tri x z K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 z w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 z w_2 w_3) w
def Braid.Twelve3_wclose_comb_y := fun {x : Word} {y : Word} {z : Word} (w' : Word) => @Tristar3.Braid.Twelve3_wclose_comb_y Word tri x y z K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 y w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) w'

end Lines
end Lines
end Tristar3
