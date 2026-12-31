module

prelude
public import LinesLaws
public import NativeEmerge

/-! The theorems of `NativeEmerge` read over the eleven lines of the readings:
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

def Emerge.law5_pbF_z := fun {z : Word} {u : Word} {v : Word} h => @Tristar3.Emerge.law5_pbF_z Word tri z K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 z w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 z w_2 w_3) (pullF z z _ _) u v h
def Emerge.law5_pbF_x := fun {x : Word} {u : Word} {v : Word} h => @Tristar3.Emerge.law5_pbF_x Word tri x K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) (pullF x x _ _) u v h
def Emerge.law25_pbB_x := fun {x : Word} {u : Word} {v : Word} h => @Tristar3.Emerge.law25_pbB_x Word tri x K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) (pullB x x _ _) u v h
def Emerge.law5_pbB_x := fun {x : Word} {u : Word} {v : Word} h => @Tristar3.Emerge.law5_pbB_x Word tri x K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) (pullB x x _ _) u v h
def Emerge.law25_pbF_z := fun {z : Word} {u : Word} {v : Word} h => @Tristar3.Emerge.law25_pbF_z Word tri z K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 z w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 z w_2 w_3) (pullF z z _ _) u v h
def Emerge.law25_pbB_y := fun {y : Word} {u : Word} {v : Word} h => @Tristar3.Emerge.law25_pbB_y Word tri y K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 y w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) (pullB y y _ _) u v h
def Emerge.law5_pbF_y := fun {y : Word} {u : Word} {v : Word} h => @Tristar3.Emerge.law5_pbF_y Word tri y K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 y w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) (pullF y y _ _) u v h
def Emerge.law5_pbB_z := fun {z : Word} {u : Word} {v : Word} h => @Tristar3.Emerge.law5_pbB_z Word tri z K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 z w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 z w_2 w_3) (pullB z z _ _) u v h
def Emerge.law25_pbF_x := fun {x : Word} {u : Word} {v : Word} h => @Tristar3.Emerge.law25_pbF_x Word tri x K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 x w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 x w_2 w_3) (pullF x x _ _) u v h
def Emerge.law25_pbF_y := fun {y : Word} {u : Word} {v : Word} h => @Tristar3.Emerge.law25_pbF_y Word tri y K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 y w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) (pullF y y _ _) u v h
def Emerge.law25_pbB_z := fun {z : Word} {u : Word} {v : Word} h => @Tristar3.Emerge.law25_pbB_z Word tri z K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 z w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 z w_2 w_3) (pullB z z _ _) u v h
def Emerge.law5_pbB_y := fun {y : Word} {u : Word} {v : Word} h => @Tristar3.Emerge.law5_pbB_y Word tri y K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 y w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 y w_2 w_3) (pullB y y _ _) u v h

end Lines
end Lines
end Tristar3
