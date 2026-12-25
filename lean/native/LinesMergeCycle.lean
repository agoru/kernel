module

prelude
public import LinesLaws
public import NativeMergeCycle

/-! The theorems of `NativeMergeCycle` read over the prelude's eleven lines, written by `gen_read.py`:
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

def doubled_pair_zyz := fun (w : Word) => @Tristar3.doubled_pair_zyz Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (Base6.exch_of carry pullF pullB meet nest eTFB) w
def merge_lap := fun (w : Word) => @Tristar3.merge_lap Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 B w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 B w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eFTB) (Base6.exch_of carry pullF pullB meet nest eBTF) (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eFBT) (pullB T T _ _) (pullB F F _ _) (pullB B B _ _) w
def doubled_pair_yxy := fun (w : Word) => @Tristar3.doubled_pair_yxy Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (Base6.exch_of carry pullF pullB meet nest eBTF) w
def cube_moves_x_zzy := fun (w : Word) => @Tristar3.cube_moves_x_zzy Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 B w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 B w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eFTB) (Base6.exch_of carry pullF pullB meet nest eBTF) (pullB T T _ _) w
def merged_pair_zy := fun (w : Word) => @Tristar3.merged_pair_zy Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (Base6.exch_of carry pullF pullB meet nest eBFT) w
def cube_moves_y_xxz := fun (w : Word) => @Tristar3.cube_moves_y_xxz Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 F w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eBFT) (pullB F F _ _) w
def merged_pair_yx := fun (w : Word) => @Tristar3.merged_pair_yx Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (Base6.exch_of carry pullF pullB meet nest eFTB) w
def cube_moves_x_xxz := fun (w : Word) => @Tristar3.cube_moves_x_xxz Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (Base6.exch_of carry pullF pullB meet nest eFTB) w
def cube_moves_x_yyx := fun (w : Word) => @Tristar3.cube_moves_x_yyx Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 F w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eBTF) (pullB T T _ _) w
def merged_pair_xz := fun (w : Word) => @Tristar3.merged_pair_xz Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (Base6.exch_of carry pullF pullB meet nest eTBF) w
def cube_moves_y_zzy := fun (w : Word) => @Tristar3.cube_moves_y_zzy Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 B w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 B w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eTFB) (pullB F F _ _) w
def cube_moves_z_xxz := fun (w : Word) => @Tristar3.cube_moves_z_xxz Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 B w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 B w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eFBT) (pullB B B _ _) w
def cube_moves_z_yyx := fun (w : Word) => @Tristar3.cube_moves_z_yyx Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 B w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 B w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eTBF) (Base6.exch_of carry pullF pullB meet nest eFBT) (pullB B B _ _) w
def doubled_pair_xzx := fun (w : Word) => @Tristar3.doubled_pair_xzx Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (Base6.exch_of carry pullF pullB meet nest eFBT) w
def cube_moves_y_yyx := fun (w : Word) => @Tristar3.cube_moves_y_yyx Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (Base6.exch_of carry pullF pullB meet nest eBFT) w
def cube_moves_z_zzy := fun (w : Word) => @Tristar3.cube_moves_z_zzy Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (Base6.exch_of carry pullF pullB meet nest eTBF) w

end Lines
end Lines
end Tristar3
