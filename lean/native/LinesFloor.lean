module

prelude
public import LinesLaws
public import NativeFloor

/-! The theorems of `NativeFloor` read over the eleven lines of the readings:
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

def Floor.tie_back := fun {a : Word} {b : Word} h => @Tristar3.Floor.tie_back Word K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) a b h
def Floor.tie_trans := fun {a : Word} {b : Word} {c : Word} h k => @Tristar3.Floor.tie_trans Word K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) a b c h k
def Floor.E13.tie_pbF_z := fun {u : Word} {v : Word} h1 => @Tristar3.Floor.E13.tie_pbF_z Word tri T F B K (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 B w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 B w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eBTF) (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eTBF) (pullF T T _ _) (pullB F F _ _) u v h1
def Floor.E13.tie_pbB_z := fun {u : Word} {v : Word} h1 => @Tristar3.Floor.E13.tie_pbB_z Word tri T F B K (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 B w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 B w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eBTF) (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eTBF) (pullF T T _ _) (pullB F F _ _) u v h1
def Floor.E13.tie_pbB_x := fun {u : Word} {v : Word} h1 => @Tristar3.Floor.E13.tie_pbB_x Word tri T F B K (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 B w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 B w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eBTF) (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eTBF) (pullF T T _ _) (pullB F F _ _) u v h1
def Floor.E13.tie_pbF_y := fun {u : Word} {v : Word} h1 => @Tristar3.Floor.E13.tie_pbF_y Word tri T F B K (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 B w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 B w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eBTF) (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eTBF) (pullF T T _ _) (pullB F F _ _) u v h1

end Lines
end Lines
end Tristar3
