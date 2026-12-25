module

prelude
public import LinesLaws
public import NativeShellWalk

/-! "Shell" here as in `NativeShellWalk`. -/

/-! The theorems of `NativeShellWalk` read over the prelude's eleven lines, written by `gen_read.py`:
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

def walk_cube_x_2 := fun (W : Word) sh2_x => @Tristar3.walk_cube_x_2 Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 B w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 B w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eFTB) (Base6.exch_of carry pullF pullB meet nest eBTF) (pullF T T _ _) W sh2_x
def join_13_11 := fun {x : Word} {y : Word} sh13_x sh11_x => @Tristar3.join_13_11 Word tri x y K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 y w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) (pullF x x _ _) (pullF y y _ _) sh13_x sh11_x
def multiple_2_3 := fun {x : Word} {y : Word} sh2_x => @Tristar3.multiple_2_3 Word tri x y K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 y w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) sh2_x
def multiple_3_2 := fun {x : Word} {y : Word} sh3_x => @Tristar3.multiple_3_2 Word tri x y K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 y w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) sh3_x
def join_3_2 := fun {x : Word} {y : Word} sh3_x sh2_x => @Tristar3.join_3_2 Word tri x y K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 y w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) (pullF x x _ _) (pullF y y _ _) sh3_x sh2_x
def walk_rev_2 := fun {x : Word} {y : Word} (W : Word) sh2_x => @Tristar3.walk_rev_2 Word tri x y K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 y w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) (pullF x x _ _) W sh2_x
def walk_cube_x_3 := fun (W : Word) sh3_x => @Tristar3.walk_cube_x_3 Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 B w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 B w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eFTB) (Base6.exch_of carry pullF pullB meet nest eBTF) (pullF T T _ _) W sh3_x
def join_6_4 := fun {x : Word} {y : Word} sh6_x sh4_x => @Tristar3.join_6_4 Word tri x y K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 y w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) (pullF x x _ _) (pullF y y _ _) sh6_x sh4_x
def multiple_5_3 := fun {x : Word} {y : Word} sh5_x => @Tristar3.multiple_5_3 Word tri x y K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 y w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) sh5_x
def multiple_3_5 := fun {x : Word} {y : Word} sh3_x => @Tristar3.multiple_3_5 Word tri x y K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 y w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) sh3_x
def walk_rev_3 := fun {x : Word} {y : Word} (W : Word) sh3_x => @Tristar3.walk_rev_3 Word tri x y K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 y w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) (pullF x x _ _) W sh3_x

end Lines
end Lines
end Tristar3
