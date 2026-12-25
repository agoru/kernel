module

prelude
public import LinesLaws
public import NativeShellFold

/-! "Shell" here as in `NativeShellFold`. -/

/-! The theorems of `NativeShellFold` read over the prelude's eleven lines, written by `gen_read.py`:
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

def shell_letters_fold_3 := fun cl => @Tristar3.shell_letters_fold_3 Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 F w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eFTB) (Base6.exch_of carry pullF pullB meet nest eTFB) (pullB T T _ _) cl
def shell_letters_fold_5 := fun cl => @Tristar3.shell_letters_fold_5 Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 B w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eFTB) (Base6.exch_of carry pullF pullB meet nest eBTF) (Base6.exch_of carry pullF pullB meet nest eBFT) (Base6.exch_of carry pullF pullB meet nest eTBF) (pullF T T _ _) (pullF B B _ _) (pullB T T _ _) cl
def hub_turns_load_zy := @Tristar3.hub_turns_load_zy Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 B w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 B w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eTBF) (pullB B B _ _)
def hub_turns_load_yx := @Tristar3.hub_turns_load_yx Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 F w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eBFT) (pullB F F _ _)
def hub_turns_load_zx := @Tristar3.hub_turns_load_zx Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 B w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 B w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eFBT) (pullB B B _ _)
def shell_letters_fold_7 := fun cl => @Tristar3.shell_letters_fold_7 Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 B w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eBTF) (Base6.exch_of carry pullF pullB meet nest eBFT) (Base6.exch_of carry pullF pullB meet nest eTBF) (pullF T T _ _) (pullF B B _ _) cl
def hub_turns_load_yz := @Tristar3.hub_turns_load_yz Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 B w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 F w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eTFB) (pullB F F _ _)
def hub_turns_load_xz := @Tristar3.hub_turns_load_xz Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 B w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 T w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eFTB) (pullB T T _ _)
def shell_letters_fold_13 := fun cl => @Tristar3.shell_letters_fold_13 Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 B w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eBTF) (Base6.exch_of carry pullF pullB meet nest eBFT) (Base6.exch_of carry pullF pullB meet nest eTBF) (pullF T T _ _) (pullF B B _ _) cl
def hub_turns_load_xy := @Tristar3.hub_turns_load_xy Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 T w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eBTF) (pullB T T _ _)
def shell_letters_fold_11 := fun cl => @Tristar3.shell_letters_fold_11 Word tri T F B K (Base6.refl meet nest pullF) (LinesLaw.tie meet nest pullF) (LinesLaw.cong carry pullF pullB meet nest) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 T w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 F w_2 w_3) (fun w_0 w_1 w_2 w_3 => Base6.n23 carry pullF pullB meet nest w_0 w_1 B w_2 w_3) (Base6.exch_of carry pullF pullB meet nest eFTB) (Base6.exch_of carry pullF pullB meet nest eBTF) (Base6.exch_of carry pullF pullB meet nest eBFT) (Base6.exch_of carry pullF pullB meet nest eTBF) (pullF T T _ _) (pullF B B _ _) (pullB T T _ _) cl

end Lines
end Lines
end Tristar3
